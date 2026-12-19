import EFX.SecondLargeReduce
import EFX.SecondReady

noncomputable section
namespace EFX.Board.Phase
open Selection
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m l : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d : ι}

/-- Finish the second crossing when the remainder exceeds a whole G layer. -/
theorem second_large (D : P.Phase q t h X i j r a p d α)
    (S : Selection.Second P q t h X r α l w b m)
    (large : P.G.card < w) (wide : 2 ≤ ⌈h+α-q⌉₊) : Solvable P.v P.s := by
  apply D.second_large_by S large wide
  · intro e z sel depth left ready le gap
    exact Last.plain (D.frame S) sel depth left D.high ready le gap
  intro e z s H cover
  exact Last.run H cover

end EFX.Board.Phase
