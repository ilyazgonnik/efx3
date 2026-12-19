import EFX.CommonLayers

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {B : ι → ℕ} {C : Finset ι} {π S : ι → ℝ}

namespace CommonMenu
variable (H : P.CommonMenu q h B C π S)
include H

theorem old_B (i j : ι) :
    (B j : ℝ)*P.R i + (flag C j : ℝ)*max 1 (P.K i) ≤ h + S i + P.R i := by
  have nn : 0 ≤ P.R i := le_trans zero_le_one (P.one_R i)
  by_cases c : j ∈ C
  · have b : (B j : ℝ) ≤ 1 := by exact_mod_cast H.mixed j c
    simp only [flag,if_pos c,Nat.cast_one,one_mul]
    linarith only [mul_le_of_le_one_left nn b,H.title i]
  simp only [flag,if_neg c,Nat.cast_zero,zero_mul,add_zero]
  rcases eq_or_ne (B j) (q+2) with e|ne
  · rw [e,Nat.cast_add,Nat.cast_ofNat]
    linarith only [H.upper j e i]
  have b : (B j : ℝ) ≤ q+1 := by
    exact_mod_cast (show B j ≤ q+1 by have := H.ordinary j c; omega)
  linarith only [mul_le_mul_of_nonneg_right b nn,H.lower i]

theorem old_C (i j : ι) (c : j ∈ C) :
    (B j : ℝ)*P.R i ≤ h + S i := by
  have b : B j ≤ q := (H.mixed j c).trans H.depth
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast b)
    (le_trans zero_le_one (P.one_R i))).trans (H.lower i)

theorem old (n : ℕ) (i j : ι) (x : Good) (pos : 0 < P.fullStack B C n j x) :
    value (P.raised i) (erase (P.fullStack B C n j) x) ≤
      value (P.raised i) (padded (P.fullStack B C n) 0 (due π h) i) := by
  apply le_of_add_le_add_right (a := P.raised i x)
  rw [value_erase _ _ _ pos]
  refine le_trans (P.fullStack_value B C n i j).1 ?_
  refine le_trans ?_ (add_le_add (H.cover n i) le_rfl)
  have cases : ∀ x : Good, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have nn := (P.pos i 0).le
  rcases cases x with rfl|rfl|rfl
  · have ng : j ∉ P.G := by intro e; simp [P.fullStack_a,flag,e] at pos
    rw [H.outside j ng,Nat.cast_zero,zero_mul,zero_add]
    have fc : (flag C j : ℝ) ≤ 1 := by exact_mod_cast flag_le C j
    have m := mul_le_of_le_one_left
      (show 0 ≤ max 1 (P.K i) by exact le_trans zero_le_one (le_max_left _ _)) fc
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (add_le_add (m.trans (H.title i))
      le_rfl) nn) (P.raised_nonneg _ _)
  · rw [P.b_val,← P.Rc i]
    linarith only [mul_le_mul_of_nonneg_right (H.old_B i j) nn]
  · have c : j ∈ C := by by_contra e; simp [P.fullStack_c,flag,e] at pos
    rw [← P.fullC_value i,flag,if_pos c,Nat.cast_one,one_mul]
    linarith only [mul_le_mul_of_nonneg_right (H.old_C i j c) nn]

/-- Add n full layers, then raise every price to h and distribute any remaining A. -/
theorem solve [Nonempty ι] (n : ℕ)
    (b : (∑ i, B i) + n * P.G.card = P.s 1)
    (budget : (∑ i, ⌈h - π i⌉₊) + n * P.Gᶜ.card ≤ P.s 0) : Solvable P.v P.s := by
  have exactStock (x : Good) (ne : x ≠ 0) : supply (P.fullStack B C n) x = P.s x := by
    have cases : ∀ x : Good, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases cases x with e|rfl|rfl
    · exact (ne e).elim
    · simpa only [supply,P.fullStack_b,Finset.sum_add_distrib,← Finset.mul_sum,sum_flag] using b
    · simpa only [supply,P.fullStack_c,sum_flag] using H.copies
  have a : supply (P.fullStack B C n) 0 = n * P.Gᶜ.card := by
    simp only [supply,P.fullStack_a,← Finset.mul_sum,sum_flag]
  obtain ⟨Y,c,f,fix⟩ := (H.prices n).finish P.raised_nonneg h P.s (H.old n)
    (by rw [a,Nat.add_comm]; exact budget) exactStock
  refine ⟨Y,c,accurate.transfer ?_ f⟩
  intro i x pos
  by_cases e : x = 0
  · rw [e,P.a_val]
  exact H.precise n i x (by rwa [← fix i x e])

end CommonMenu
end EFX.Board
