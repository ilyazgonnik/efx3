import EFX.BridgeSeed
import EFX.BridgeGreedy

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

variable {L : ℝ} {A T : ℕ}
omit [Fintype ι] [DecidableEq ι] in
theorem Fill.tight (H : Fill v N x y z) (hj : j ∈ N) (p : 0 < y j) :
    N.card*(rate v (x j) (y j) - v) + v ≤ ((∑ l ∈ N, x l) : ℝ) + z*v := by
  classical
  let D := rate v (x j) (y j) - v
  have k := Finset.sum_le_sum (s := N) (f := fun i => D + if i = j then v else 0)
    (g := fun i => rate v (x i) (y i)) (by
      intro i hi
      by_cases e : i = j
      · simp [e,D]
      simpa [e,D] using H.minimum i hi j hj p)
  simpa [Finset.sum_add_distrib,hj,H.total,D,mul_sub] using k

omit [Fintype ι] [DecidableEq ι] in
theorem Fill.low (H : Fill v N x y z) (non : N.Nonempty) (pos : 0 < v)
    (hi : ∀ l ∈ N, x l ≤ T+1) (uni : (∀ l ∈ N, x l ≤ T) ∨ ∀ l ∈ N, T ≤ x l)
    (total : ((∑ l ∈ N, x l) : ℝ) + z*v = N.card*L)
    (fl : T = ⌊L⌋₊) (sm : v ≤ 1) :
    ∀ i ∈ N, ∀ j ∈ N, Covers v (rate v (x i) (y i)) (x j) (y j) := by
  have nn : 0 ≤ L := by
    have p : 0 < (N.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr non
    apply nonneg_of_mul_nonneg_right _ p
    rw [← total]; positivity
  have bot : (T : ℝ) ≤ L := fl ▸ Nat.floor_le nn
  intro i im j jm
  refine by_price sm ?_ (H.minimum i im j jm)
  rcases uni with u|u
  · apply le_trans (sub_le_sub_right (show (x j : ℝ) ≤ T by exact_mod_cast u j jm) 1)
    exact H.reach (L := L) (fun l m =>
      le_trans (by exact_mod_cast u l m : (x l : ℝ) ≤ T) bot) total.ge (by linarith) pos im
  have a : (x j : ℝ) ≤ T+1 := by exact_mod_cast hi j jm
  have b : (T : ℝ) ≤ x i := by exact_mod_cast u i im
  unfold rate
  linarith only [a,b,mul_nonneg (Nat.cast_nonneg (y i)) pos.le]

omit [Fintype ι] [DecidableEq ι] in
theorem Fill.count (H : Fill v N x y z)
    (total : ((∑ l ∈ N, x l) : ℝ) + z*v = N.card*L)
    (fl : T = ⌊L⌋₊) (pos : 0 < v) (jM : j ∈ N) (p : 0 < y j) :
    x j ≤ T := by
  have min := H.min_le jM p total.le
  have one : (1 : ℝ) ≤ y j := by exact_mod_cast p
  have lt : (x j : ℝ) < (T : ℝ)+1 := by
    have above : L < (T : ℝ)+1 := by rw [fl]; exact Nat.lt_floor_add_one L
    unfold rate at min
    linarith only [above,min,le_mul_of_one_le_left pos.le one]
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

omit [DecidableEq ι] in
theorem to_true (eq : P.rho d = v)
    (sm : v ≤ 1) (a : i ∈ N) (b : j ∈ N) (le : P.rho i ≤ v)
    (low : ∀ l ∈ N, l ≠ d → T ≤ x l)
    (hi : ∀ l ∈ N, x l ≤ T+1) (count : 0 < y j → x j ≤ T)
    (safe : Covers v (rate v (x i) (y i)) (x j) (y j)) :
    Covers (P.rho i) (rate (P.rho i) (x i) (y i)) (x j) (y j) := by
  by_cases e : i = d
  · rwa [e,eq,← e]
  refine transfer_F (P.rho_pos i).le le sm ?_
    (fun p => (count p).trans (low i a e)) safe
  rw [sub_le_iff_le_add]
  exact_mod_cast ((hi j b).trans (Nat.succ_le_succ (low i a e)))

end EFX.Board.Bridge
