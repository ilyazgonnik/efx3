import EFX.BridgeCore

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

structure Fill (v : ℝ) (N : Finset ι) (x y : ι → ℕ) (z : ℕ) : Prop where
  stock : ∑ l ∈ N, y l = z
  minimum : ∀ i ∈ N, ∀ j ∈ N, 0 < y j → rate v (x j) (y j) - v ≤ rate v (x i) (y i)

omit [Fintype ι] [DecidableEq ι] in
theorem fill (x : ι → ℕ) (z : ℕ) (non : N.Nonempty) (pos : 0 < v) :
    ∃ y, Fill v N x y z := by
  classical
  induction z with
  | zero => exact ⟨fun _ => 0,by constructor <;> simp⟩
  | succ z ih =>
    obtain ⟨y,H⟩ := ih
    obtain ⟨k,mem,least⟩ := Finset.exists_min_image N (fun i => rate v (x i) (y i)) non
    let w := fun i => y i + if i = k then 1 else 0
    have mono (i : ι) : rate v (x i) (y i) ≤ rate v (x i) (w i) := by
      by_cases h : i = k
      · simp [rate,w,h]; linarith
      · simp [w,h]
    refine ⟨w,?_,?_⟩
    · simp [w,Finset.sum_add_distrib,H.stock,mem]
    · intro i m j n p
      apply le_trans _ (mono i)
      by_cases e : j = k
      · subst j
        rw [show rate v (x k) (w k) - v = rate v (x k) (y k) by simp [w,rate]; ring]
        exact least i m
      have g : w j = y j := by simp [w,e]
      rw [g] at p ⊢
      exact H.minimum i m j n p

omit [Fintype ι] [DecidableEq ι] in
theorem by_price {a b : ℕ} {u : ℝ} (small : v ≤ 1)
    (pa : (a : ℝ)-1 ≤ u) (pb : 0 < b → rate v a b - v ≤ u) : Covers v u a b := by
  refine ⟨fun _ => ?_,pb⟩
  rcases Nat.eq_zero_or_pos b with h|h
  · simpa [rate,h] using pa
  linarith only [small,pb h]

theorem transfer_left {w a b c d : ℝ} (pos : 0 ≤ w) (le : w ≤ v) (h : a ≤ c)
    (e : a+b*v ≤ c+d*v) : a+b*w ≤ c+d*w := by
  rcases le_total b d with g|g
  · exact add_le_add h (mul_le_mul_of_nonneg_right g pos)
  linarith only [e,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr g)]

theorem transfer_right {w a b c d : ℝ} (le : v ≤ w) (h : b ≤ d)
    (e : a+b*v ≤ c+d*v) : a+b*w ≤ c+d*w := by
  linarith only [e,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr h)]

theorem transfer_F {w : ℝ} {a b c d : ℕ} (pos : 0 ≤ w) (le : w ≤ v) (small : v ≤ 1)
    (a1 : (a : ℝ)-1 ≤ c) (a2 : 0 < b → a ≤ c)
    (pay : Covers v (rate v c d) a b) : Covers w (rate w c d) a b := by
  obtain ⟨p,t⟩ := pay
  apply by_price (le.trans small)
  · rcases Nat.eq_zero_or_pos a with g|g
    · rw [g,Nat.cast_zero,rate]
      linarith only [Nat.cast_nonneg c (α := ℝ),mul_nonneg (Nat.cast_nonneg d) pos]
    have e := p g
    unfold rate at e ⊢
    linarith only [transfer_left (b := (b : ℝ)) (d := (d : ℝ)) pos le a1 (by linarith only [e]),
      mul_nonneg (Nat.cast_nonneg b) pos]
  · intro k
    have e := t k
    unfold rate at e ⊢
    have q := transfer_left (b := (b : ℝ)-1) (d := (d : ℝ)) pos le
      (show (a : ℝ) ≤ c by exact_mod_cast a2 k) (by linarith only [e])
    linarith only [q]

theorem transfer_G {w : ℝ} {a b d : ℕ} (le : v ≤ w) (pos : 0 < v) (_small : v ≤ 1)
    (pay : Covers v (rate v 0 d) a b) : Covers w (rate w 0 d) a b := by
  obtain ⟨p,t⟩ := pay
  constructor
  · intro k
    have e := p k
    unfold rate at e ⊢
    rw [Nat.cast_zero] at e
    have m : (b : ℝ) ≤ d := by
      apply le_of_mul_le_mul_right _ pos
      linarith only [e,show (1 : ℝ) ≤ a by exact_mod_cast k]
    have g := transfer_right (a := (a : ℝ)-1) (c := 0) le m (by linarith only [e])
    linarith only [g,Nat.cast_zero (R := ℝ)]
  · intro k
    have e := t k
    unfold rate at e ⊢
    rw [Nat.cast_zero] at e
    have m : (b : ℝ)-1 ≤ d := by
      apply le_of_mul_le_mul_right _ pos
      linarith only [e,Nat.cast_nonneg a (α := ℝ)]
    have g := transfer_right (a := (a : ℝ)) (c := 0) le m (by linarith only [e])
    linarith only [g,Nat.cast_zero (R := ℝ)]

namespace Fill
variable {L : ℝ} (H : Fill v N x y z)
include H

omit [Fintype ι] [DecidableEq ι] in
theorem total : ∑ l ∈ N, rate v (x l) (y l) = ((∑ l ∈ N, x l) : ℝ) + z*v := by
  simp [rate,Finset.sum_add_distrib,← Finset.sum_mul,← Nat.cast_sum,H.stock]

omit [Fintype ι] [DecidableEq ι] in
theorem bound (hi : i ∈ N) : y i ≤ z := by
  rw [← H.stock]
  exact Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) hi

omit [Fintype ι] [DecidableEq ι] in
theorem min_le (hj : j ∈ N) (p : 0 < y j)
    (total : ((∑ l ∈ N, x l) : ℝ) + z*v ≤ N.card*L) :
    rate v (x j) (y j) - v ≤ L := by
  have t := Finset.sum_le_sum (fun i hi => H.minimum i hi j hj p)
  rw [H.total,Finset.sum_const,nsmul_eq_mul] at t
  exact le_of_mul_le_mul_left (t.trans total) (by exact_mod_cast Finset.card_pos.mpr ⟨j,hj⟩)

omit [Fintype ι] [DecidableEq ι] in
theorem reach {b : ℝ} (top : ∀ j ∈ N, (x j : ℝ) ≤ L)
    (total : N.card*L ≤ ((∑ l ∈ N, x l) : ℝ) + z*v)
    (fit : b+v ≤ L) (pos : 0 < v) (hi : i ∈ N) : b ≤ rate v (x i) (y i) := by
  by_contra! f
  have upper (j : ι) (m : j ∈ N) : rate v (x j) (y j) ≤ L := by
    rcases Nat.eq_zero_or_pos (y j) with e|e
    · simpa [rate,e] using top j m
    linarith only [H.minimum i hi j m e,f,fit]
  have g := Finset.sum_lt_sum upper ⟨i,hi,show rate v (x i) (y i) < L by linarith⟩
  rw [H.total,Finset.sum_const,nsmul_eq_mul] at g
  exact (not_lt.mpr total) g

end Fill
end EFX.Board.Bridge
