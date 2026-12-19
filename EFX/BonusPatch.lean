import EFX.BonusBase

noncomputable section
namespace EFX.Board.Bonus
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h p y : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {N W C V Z O : Finset ι} {α S : ι → ℝ}

/-- A change of titles within N that preserves their number. -/
def patched (X : ι → Jump.Pick) (N Z : Finset ι) := (owners X \ N) ∪ Z

theorem patch_on (a : i ∈ N) : i ∈ patched X N Z ↔ i ∈ Z := by simp [patched,a]

theorem patch_off (b : Z ⊆ N) (a : i ∉ N) : i ∈ patched X N Z ↔ i ∈ owners X := by
  have nz : i ∉ Z := fun z => a (b z)
  simp [patched,a,nz]

theorem patch_count (b : Z ⊆ N) (c : Z.card = (N ∩ owners X).card) :
    (patched X N Z).card = (owners X).card := by
  have d : Disjoint (owners X \ N) Z :=
    Finset.disjoint_left.mpr fun _ i j => (Finset.mem_sdiff.mp i).2 (b j)
  rw [patched,Finset.card_union_of_disjoint d,c,Finset.inter_comm N,
    Finset.card_sdiff_add_card_inter]

theorem patch_out (b : Z ⊆ N) (ng : N ⊆ P.G) :
    P.Gᶜ \ patched X N Z = P.Gᶜ \ owners X := by
  ext i
  simp only [Finset.mem_sdiff,Finset.mem_compl]
  by_cases g : i ∈ P.G
  · simp [g]
  rw [patch_off b (fun u => g (ng u))]

theorem sum_count (P : Board ι) (q : ℕ) (C V W : Finset ι) :
    ∑ i, count P q C V W i = q*(P.G \ C).card + V.card + W.card := by
  simp only [count,Finset.sum_add_distrib,← Finset.mul_sum,sum_flag]

omit [DecidableEq ι] in
theorem group (active : N = P.G.filter (fun b => h-q < P.R b)) : N ⊆ P.G := by
  rw [active]
  exact Finset.filter_subset _ _

theorem inactive (height : (q : ℝ)+1 ≤ h) (active : N = P.G.filter (fun b => h-q < P.R b))
    (a : i ∉ N) : P.R i ≤ h-q := by
  by_cases g : i ∈ P.G
  · exact le_of_not_gt (fun lt => a (active.symm ▸ Finset.mem_filter.mpr ⟨g,lt⟩))
  rw [P.outside g]
  linarith only [height]

theorem upper_active (H : P.Book q t h X r) (hard : h-q < t)
    (active : N = P.G.filter (fun b => h-q < P.R b)) : uppers X ⊆ N \ (N ∩ owners X) := by
  intro i hi
  obtain ⟨g,nt⟩ := Finset.mem_sdiff.mp (H.hit.extra hi)
  have tR := (H.high i hi).2.trans (sub_le_self _ (le_max_left _ _))
  refine Finset.mem_sdiff.mpr ⟨?_,fun c => nt (Finset.mem_inter.mp c).2⟩
  rw [active]
  exact Finset.mem_filter.mpr ⟨g,hard.trans_le tR⟩

omit [Fintype ι] in
theorem extra_nonneg (W O : Finset ι) (a : 0 ≤ y) (b : y ≤ p) (i : ι) :
    0 ≤ Quota.charge W O p y i := by
  by_cases w : i ∈ W
  · rw [Quota.charge,if_pos w]
    split
    · exact a.trans b
    · exact sub_nonneg.mpr b
  simp [Quota.charge,w]

/-- The rent outside the active population is the old surplus. -/
def extend (P : Board ι) (q : ℕ) (t h : ℝ) (N : Finset ι) (S : ι → ℝ) (i : ι) :=
  if i ∈ N then S i else P.surplus q t h i

/-- Outside N, assigned and offered roles coincide with initial ordinary
or C positions. This calculation does not require the observer to be inactive. -/
theorem static_net (cz : Z ⊆ N) (vn : V ⊆ N) (wn : W ⊆ N)
    (zero : ∀ j ∉ N, α j = 0) (a : j ∉ N) :
    netValue P q h (patched X N Z) V W α i j =
      if j ∈ owners X then P.K i-h else if j ∈ P.G then (q : ℝ)*(P.R i-1) else 0 := by
  have nv : j ∉ V := fun u => a (vn u)
  have nw : j ∉ W := fun u => a (wn u)
  have eq := patch_off (i := j) (X := X) cz a
  by_cases c : j ∈ owners X <;> by_cases g : j ∈ P.G <;>
    simp only [netValue,count,bill,flag,eq,Finset.mem_sdiff,c,g,nv,nw,zero j a] <;>
    simp
  all_goals ring

theorem static_own (H : P.Book q t h X r) (hard : h-q < t)
    (active : N = P.G.filter (fun b => h-q < P.R b))
    (cz : Z ⊆ N) (vn : V ⊆ N) (wn : W ⊆ N) (zero : ∀ j ∉ N, α j = 0) (a : i ∉ N) :
    netValue P q h (patched X N Z) V W α i i = P.surplus q t h i := by
  rw [static_net cz vn wn zero a]
  have o := H.choice i
  rcases e : X i with _ | b
  · rw [e] at o
    rw [if_pos ((mem_owners _ _).mpr e),title_eq o]
  · cases b
    · rw [e] at o
      rw [if_neg (by simp [e]),lower_eq o]
      split
      · rfl
      · rename_i g
        simp [P.outside g]
    · exact (a (Finset.mem_sdiff.mp (upper_active H hard active
        ((mem_uppers _ _).mpr e))).1).elim

/-- A premium cannot increase demand for any inactive row. -/
theorem inactive_bound (height : (q : ℝ)+1 ≤ h) (active : N = P.G.filter (fun b => h-q < P.R b))
    (none : i ∉ N) (nn : 0 ≤ α j) :
    netValue P q h C V W α i j ≤ P.surplus q t h i := by
  have step := inactive height active none
  have f := mul_le_mul_of_nonneg_right step
    (show (0 : ℝ) ≤ (flag V j : ℝ) + flag W j by positivity)
  by_cases c : j ∈ C
  · simp [netValue,count,bill,flag,c]
    simp [flag] at f
    linarith only [f,nn,P.surplusC q t h i]
  by_cases g : j ∈ P.G <;>
    simp [netValue,count,bill,flag,c,g] <;>
    simp [flag] at f <;>
    linarith only [f,nn,P.surplusB q t h i,P.surplus_nn q t h i]

end EFX.Board.Bonus
