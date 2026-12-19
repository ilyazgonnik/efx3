import EFX.Defs

/-!
At a fixed price, every agent has a set of eligible roles. A C role costs
zero B. The ordinary roles cost either zero (outside G), or q or q+1.
The allowed choices can be arbitrary subsets, including ties.
-/
namespace EFX.Jump
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Pick := Option Bool
def c : Pick → ℕ
  | none => 1
  | some _ => 0

def b (G : Finset ι) (q : ℕ) (i : ι) (x : Pick) : ℕ :=
  if i ∈ G then match x with
    | none => 0
    | some false => q
    | some true => q+1
  else 0

def total (w : ι → Pick → ℕ) (X : ι → Pick) := ∑ i, w i (X i)
def C (X : ι → Pick) := total (fun _ => c) X
def B (G : Finset ι) (q : ℕ) := total (b G q)
def diff (Y : ι → Pick) (i : ι) (p : Pick) := if p = Y i then 0 else 1
def move (X Y : ι → Pick) (i : ι) := Function.update X i (Y i)

theorem sum_move (w : ι → Pick → ℕ) (X Y : ι → Pick) (i : ι) :
    total w (move X Y i) + w i (X i) = total w X + w i (Y i) := by
  have e : (∑ j ∈ Finset.univ.erase i, w j (move X Y i j)) =
      ∑ j ∈ Finset.univ.erase i, w j (X j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [move,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold total
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun j => w j (X j)) (Finset.mem_univ i),
      e,show move X Y i i = Y i by simp [move]]
  omega

theorem closer {X Y : ι → Pick} {i : ι} (ne : X i ≠ Y i) :
    total (diff Y) (move X Y i) < total (diff Y) X := by
  have h := sum_move (diff Y) X Y i
  simp [diff, ne] at h ⊢
  omega

omit [Fintype ι] in
theorem valid {P : ι → Pick → Prop} {X Y : ι → Pick}
    (hx : ∀ i, P i (X i)) (hy : ∀ i, P i (Y i)) (i j : ι) :
    P j (move X Y i j) := by
  by_cases h : j = i
  · subst j
    simpa [move] using hy i
  · simpa [move,h] using hx j

theorem nonc {x : Pick} (h : x ≠ none) : c x = 0 := by
  cases x with
  | none => exact (h rfl).elim
  | some => rfl

omit [Fintype ι] in
theorem ordinary {x y : Pick} (hx : x ≠ none) (hy : y ≠ none) (G : Finset ι)
    (q : ℕ) (i : ι) : b G q i y ≤ b G q i x + 1 := by
  obtain ⟨x,rfl⟩ := Option.ne_none_iff_exists'.mp hx
  obtain ⟨y,rfl⟩ := Option.ne_none_iff_exists'.mp hy
  cases x <;> cases y <;> by_cases hm : i ∈ G <;> simp [b,hm]
  omega

/-- A skipped integer must lie inside a single exchange of the C role
between opposite groups. The upper endpoint differs by at most q+1. -/
theorem straddle (P : ι → Pick → Prop) (G : Finset ι) (q k target : ℕ)
    (Y : ι → Pick) (hy : ∀ i, P i (Y i)) (cy : C Y = k) (high : target < B G q Y)
    (skip : ∀ W, (∀ i, P i (W i)) → C W = k → B G q W ≠ target)
    (X : ι → Pick) (hx : ∀ i, P i (X i)) (cx : C X = k) (low : B G q X < target) :
    ∃ W i j, (∀ l, P l (W l)) ∧ C W = k ∧ W i = none ∧ W j ≠ none ∧
      i ∈ G ∧ j ∉ G ∧ Y i ≠ none ∧ Y j = none ∧
      B G q W < target ∧ target < B G q (move (move W Y i) Y j) ∧
      B G q (move (move W Y i) Y j) ≤ B G q W + q + 1 := by
  by_cases h : ∃ i, X i = none ∧ Y i ≠ none
  · obtain ⟨i,xi,yi⟩ := h
    have hj : ∃ j, X j ≠ none ∧ Y j = none := by
      by_contra! hn
      have strict : C Y < C X := by
        unfold C total
        apply Finset.sum_lt_sum
        · intro j _
          change c (Y j) ≤ c (X j)
          by_cases nt : X j = none
          · rw [nt]; cases Y j <;> simp [c]
          · have ny := hn j nt
            rw [nonc ny]
            exact Nat.zero_le _
        · exact ⟨i, Finset.mem_univ _,by change c (Y i) < c (X i); rw [xi, nonc yi]; decide⟩
      omega
    obtain ⟨j,xj,yj⟩ := hj
    have ne : j ≠ i := fun e => xj (e ▸ xi)
    let T := move X Y i
    let W := move T Y j
    have tj : T j = X j := Function.update_of_ne ne _ _
    have ok : ∀ l, P l (W l) := valid (valid hx hy i) hy j
    have cW : C W = k := by
      have p := sum_move (fun _ => c) X Y i
      have e := sum_move (fun _ => c) T Y j
      change C T + c (X i) = C X + c (Y i) at p
      change C W + c (T j) = C T + c (Y j) at e
      rw [xi,nonc yi] at p
      rw [tj,yj,nonc xj] at e
      simp only [c] at p e
      omega
    by_cases hn : B G q W < target
    · have dec : total (diff Y) W < total (diff Y) X :=
        lt_trans (closer (X := T) (Y := Y) (i := j) (by rw [tj,yj]; exact xj))
          (closer (X := X) (Y := Y) (i := i) (by rw [xi]; exact Ne.symm yi))
      exact straddle P G q k target Y hy cy high skip W ok cW hn
    have over := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (skip W ok cW))
    have p := sum_move (b G q) X Y i
    have e := sum_move (b G q) T Y j
    change B G q T + b G q i (X i) = B G q X + b G q i (Y i) at p
    change B G q W + b G q j (T j) = B G q T + b G q j (Y j) at e
    rw [xi,show b G q i none = 0 by simp [b]] at p
    rw [tj,yj,show b G q j none = 0 by simp [b]] at e
    have ig : i ∈ G := by
      by_contra ni
      simp [b,ni] at p
      omega
    have up : b G q i (Y i) ≤ q+1 := by
      cases Y i with
      | none => simp [b]
      | some z => cases z <;> simp [b,ig]
    have jg : j ∉ G := by
      intro mem
      have down : q ≤ b G q j (X j) := by
        cases h : X j with
        | none => exact (xj h).elim
        | some z => cases z <;> simp [b,mem]
      omega
    refine ⟨X,i,j,hx,cx,xi,xj,ig,jg,yi,yj,low,over,?_⟩
    change B G q W ≤ _
    omega
  · push_neg at h
    have grow : ∃ i, b G q i (X i) < b G q i (Y i) := by
      by_contra! no
      have e : B G q Y ≤ B G q X := Finset.sum_le_sum fun i _ => no i
      omega
    obtain ⟨i,hi⟩ := grow
    have yi : Y i ≠ none := by intro y; simp [y,b] at hi
    have xi : X i ≠ none := fun x => yi (h i x)
    have ne : X i ≠ Y i := fun e => (ne_of_lt hi) (congrArg (b G q i) e)
    have cm : C (move X Y i) = k := by
      have p := sum_move (fun _ => c) X Y i
      change C (move X Y i) + c (X i) = C X + c (Y i) at p
      rw [nonc xi,
          nonc yi] at p
      omega
    have bm : B G q (move X Y i) < target := by
      have p := sum_move (b G q) X Y i
      change B G q (move X Y i) + _ = B G q X + _ at p
      have lim := ordinary xi yi G q i
      have bad := skip _ (valid hx hy i) cm
      omega
    have dec := closer ne
    exact straddle P G q k target Y hy cy high skip _ (valid hx hy i) cm bm
termination_by total (diff Y) X
decreasing_by all_goals exact dec
end EFX.Jump
