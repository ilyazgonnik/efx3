import EFX.LongData

/-! Ordinary positions in the last incomplete layer. -/
noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y z s p k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {D : Layout ι} {T U V Z : Finset ι} {Y W : Allocation ι}

def active (h : ℝ) (b z p : ℕ) (V : Bundle) :=
  (∃ y, z ≤ y ∧ y ≤ z+p ∧ V = ab (⌊h⌋₊-b) y) ∨
  (∃ y, 1 ≤ y ∧ y ≤ 1+p ∧ V = ab ⌊h⌋₊ y) ∨
  (∃ y ≤ p, V = ab (⌊h⌋₊+1) y)

end EFX.Board.Selection.Last

