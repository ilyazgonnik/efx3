import EFX.Ladder

namespace EFX.Board.Ladder
variable {ι : Type} [DecidableEq ι]

/-- Whole increments strictly below a cap. At every tie b can take
priority. Each last charged unit is affordable at every current price. -/
structure Tick (S : Finset ι) (c : ι → ℝ) (b : ι) (x : ι → ℕ) (lo hi : ℝ) : Prop where
  low : ∀ l ∈ S, lo ≤ c l + x l
  cap : ∀ l ∈ S, 0 < x l → c l + x l - 1 < hi
  paid : ∀ v ∈ S, 0 < x v → ∀ l ∈ S, c v + x v - 1 ≤ c l + x l
  first : b ∈ S → ∀ v ∈ S, 0 < x v → c v + x v - 1 < c b + x b

theorem ticks (S : Finset ι) (c : ι → ℝ) (b : ι) (lo hi : ℝ)
    (order : lo ≤ hi) (n : ℕ)
    (least : (∑ j ∈ S, ⌈lo - c j⌉₊) ≤ n)
    (most : n ≤ ∑ j ∈ S, ⌈hi - c j⌉₊) :
    ∃ x, (∑ l ∈ S, x l) = n ∧ Tick S c b x lo hi := by
  induction n, least using Nat.le_induction with
  | base =>
    let y := fun j => ⌈lo - c j⌉₊
    have low (l : ι) : lo ≤ c l + y l := by
      unfold y
      linarith only [Nat.le_ceil (lo-c l)]
    have high (l : ι) (pos : 0 < y l) : c l + y l - 1 < lo := by
      unfold y
      linarith only [Nat.ceil_lt_add_one (Nat.ceil_pos.mp pos).le]
    exact ⟨y,rfl,fun l _ => low l, fun l _ pos => (high l pos).trans_le order,
      fun l _ pos k _ => (high l pos).le.trans (low k),
      fun _ l _ pos => (high l pos).trans_le (low b)⟩
  | succ n h ih =>
    obtain ⟨x,total,T⟩ := ih (by omega)
    have under : ∃ l ∈ S, c l + x l < hi := by
      by_contra! z
      have e : (∑ l ∈ S, ⌈hi-c l⌉₊) ≤ ∑ l ∈ S, x l :=
        Finset.sum_le_sum fun l m => Nat.ceil_le.mpr (by linarith only [z l m])
      omega
    obtain ⟨l,lS,lhi⟩ := under
    have choose : ∃ k ∈ S, (∀ j ∈ S, c k + x k ≤ c j + x j) ∧
        (b ∈ S → b ≠ k → c k + x k < c b + x b) := by
      obtain ⟨w,ws,m⟩ := Finset.exists_min_image S (fun j => c j + x j) ⟨l,lS⟩
      by_cases pick : b ∈ S ∧ c b + x b ≤ c w + x w
      · exact ⟨b,pick.1,fun j jm => pick.2.trans (m j jm),fun _ ne => (ne rfl).elim⟩
      exact ⟨w,ws,m,fun bs _ => lt_of_not_ge fun e => pick ⟨bs,e⟩⟩
    obtain ⟨k,ks,m,f⟩ := choose
    let y : ι → ℕ := fun u => x u + if u = k then 1 else 0
    have mono (u : ι) : (x u : ℝ) ≤ y u := by
      exact_mod_cast (show x u ≤ y u from Nat.le_add_right _ _)
    have old {u : ι} (ne : u ≠ k) : y u = x u := by simp [y,ne]
    have new : c k + y k - 1 = c k + x k := by simp [y]; ring
    refine ⟨y,?_,?_,?_,?_,?_⟩
    · simp [y,Finset.sum_add_distrib,total,ks]
    · intro u us
      exact (T.low u us).trans (add_le_add le_rfl (mono u))
    · intro u us pos
      by_cases e : u = k
      · rw [e,new]; exact (m l lS).trans_lt lhi
      rw [old e] at pos ⊢
      exact T.cap u us pos
    · intro u us pos v vs
      apply le_trans _ (add_le_add le_rfl (mono v))
      by_cases e : u = k
      · rw [e,new]; exact m v vs
      rw [old e] at pos ⊢
      exact T.paid u us pos v vs
    · intro bs u us pos
      by_cases e : u = k
      · rw [e,new]
        by_cases bk : b = k
        · rw [bk]; linarith only [new]
        rw [old bk]
        exact f bs bk
      rw [old e] at pos ⊢
      exact (T.first bs u us pos).trans_le (add_le_add le_rfl (mono b))

end EFX.Board.Ladder
