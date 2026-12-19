import EFX.BookPrice
import EFX.TargetPrice

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {B : ι → ℕ} {C : Finset ι} {π S : ι → ℝ}

/-- Initial A cost before adding bonus B copies, at the old price vector. -/
def originalCost (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) :=
  (P.Gᶜ \ owners X).card * ⌈h⌉₊ +
    ∑ k ∈ P.G \ owners X, ⌈h - tag q t h X k⌉₊

/-- Physical conditions for a common-premium menu at height h. -/
structure CommonMenu (P : Board ι) (q : ℕ) (h : ℝ) (B : ι → ℕ)
    (C : Finset ι) (π S : ι → ℝ) : Prop where
  depth : 1 ≤ q
  outside : ∀ j, j ∉ P.G → B j = 0
  ordinary : ∀ j, j ∉ C → B j ≤ q+2
  mixed : ∀ j ∈ C, B j ≤ 1
  copies : C.card = P.s 2
  accurate : ∀ j ∈ C, 1 ≤ P.K j
  own : ∀ i, (B i : ℝ)*P.R i + (flag C i : ℝ)*max 1 (P.K i) = π i + S i
  demand : ∀ i j, (B j : ℝ)*P.R i + (flag C j : ℝ)*max 1 (P.K i) ≤ π j + S i
  lower : ∀ i, (q : ℝ)*P.R i ≤ h + S i
  title : ∀ i, max 1 (P.K i) ≤ h + S i
  upper : ∀ j, B j = q+2 → ∀ i, ((q : ℝ)+1)*P.R i ≤ h + S i

end EFX.Board
