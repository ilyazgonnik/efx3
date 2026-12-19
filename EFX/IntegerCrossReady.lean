import EFX.IntegerCrossBy
import EFX.SecondReady

/-! The short second crossing closes after applying the terminal
circulation to the remaining ordinary F positions. -/
noncomputable section
namespace EFX.Board.Phase
open Selection
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m l : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d : ι}

theorem short_second (D : P.Phase q t h X i j r a p d α)
    (T : Selection.Second P q t h X r α l w b m) (small : w ≤ P.G.card) : Solvable P.v P.s :=
  D.short_second_by T small (fun _ _ _ H cover => Selection.Last.run H cover)

end EFX.Board.Phase
