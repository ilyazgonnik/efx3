import EFX.CommonMenu
/-! Extra full layers preserve the common price comparisons. -/
noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {B : ι → ℕ} {C : Finset ι} {π S : ι → ℝ}

def fullStack (P : Board ι) (B : ι → ℕ) (C : Finset ι) (n : ℕ) : Allocation ι :=
  fun j => (parcel (B j) 1 + parcel (flag C j) 2) +
    parcel n (if j ∈ P.G then 1 else 0)

theorem fullStack_a (P : Board ι) (B : ι → ℕ) (C : Finset ι) (n : ℕ) (j : ι) :
    P.fullStack B C n j 0 = n * flag P.Gᶜ j := by
  by_cases g : j ∈ P.G <;> simp [fullStack,g,flag,parcel]

theorem fullStack_b (P : Board ι) (B : ι → ℕ) (C : Finset ι) (n : ℕ) (j : ι) :
    P.fullStack B C n j 1 = B j + n * flag P.G j := by
  by_cases g : j ∈ P.G <;> simp [fullStack,g,flag,parcel]

theorem fullStack_c (P : Board ι) (B : ι → ℕ) (C : Finset ι) (n : ℕ) (j : ι) :
    P.fullStack B C n j 2 = flag C j := by
  by_cases g : j ∈ P.G <;> simp [fullStack,g,flag,parcel]

omit [DecidableEq ι] in
theorem fullC_value (P : Board ι) (i : ι) :
    max 1 (P.K i) * P.v i 0 = P.raised i 2 := by
  rw [max_mul_of_nonneg _ _ (P.pos i 0).le,one_mul,P.Kc,P.c_val]

theorem fullStack_value (P : Board ι) (B : ι → ℕ) (C : Finset ι) (n : ℕ) (i j : ι) :
    let target := ((B j : ℝ)*P.R i + (flag C j : ℝ)*max 1 (P.K i)
       + (n : ℝ)*P.R i) * P.v i 0
    value (P.raised i) (P.fullStack B C n j) ≤ target ∧
      (i = j → value (P.raised i) (P.fullStack B C n j) = target) := by
  dsimp only
  rw [fullStack,value_add,value_add,value_parcel,value_parcel,value_parcel,P.b_val,
    add_mul,add_mul,mul_assoc,mul_assoc (flag C j : ℝ),mul_assoc (n : ℝ),P.Rc,P.fullC_value]
  by_cases g : j ∈ P.G
  · rw [if_pos g,P.b_val]
    exact ⟨le_rfl,fun _ => rfl⟩
  rw [if_neg g,P.a_val]
  refine ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)),?_⟩
  rintro rfl
  rw [big,max_eq_left (P.other _ g)]

namespace CommonMenu
variable (H : P.CommonMenu q h B C π S)
include H

theorem precise (n : ℕ) : P.accurate (P.fullStack B C n) := by
  intro i x pos
  have cases : ∀ x : Good, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases cases x with rfl|rfl|rfl
  · exact P.a_val i
  · have g : i ∈ P.G := by
      by_contra out
      simp [P.fullStack_b,H.outside i out,flag,out] at pos
    rw [P.b_val,big,max_eq_right (P.group _ g)]
  · have c : i ∈ C := by by_contra o; simp [P.fullStack_c,flag,o] at pos
    have u := H.accurate i c
    have k : P.v i 0 ≤ P.v i 2 := by simpa [K,le_div_iff₀ (P.pos i 0)] using u
    rw [P.c_val,max_eq_right k]

theorem own_value (n : ℕ) (i : ι) :
    value (P.raised i) (P.fullStack B C n i) =
      (π i + S i + (n : ℝ)*P.R i) * P.v i 0 := by
  rw [(P.fullStack_value B C n i i).2 rfl,H.own]

theorem prices (n : ℕ) : Prices P.raised (P.fullStack B C n) 0 π := by
  apply prices_of_support 0 π P.minimum
  intro i j
  rw [H.own_value,P.a_val]
  refine le_trans (P.fullStack_value B C n i j).1 ?_
  linarith only [mul_le_mul_of_nonneg_right (H.demand i j) (P.pos i 0).le]

theorem cover (n : ℕ) (i : ι) :
    (h + S i + (n : ℝ)*P.R i) * P.v i 0 ≤
      value (P.raised i) (padded (P.fullStack B C n) 0 (due π h) i) := by
  rw [padded_value,H.own_value,P.a_val]
  have bound := due_pays π h i
  unfold totalPrice at bound
  linarith only [mul_le_mul_of_nonneg_right bound (P.pos i 0).le]

end CommonMenu
end EFX.Board
