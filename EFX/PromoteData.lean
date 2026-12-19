import EFX.SelectionData

/-! A transfer with optional promotions before a full G layer.
The saved A and B charge are kept distinct in the stock balances. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}

namespace Selection
variable {saved bonus : ℕ}

structure AdjustedFunded (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (r : ℕ) (a : ℝ) (saved bonus l w m : ℕ) : Prop where
  stock : r = w+P.G.card+l*P.G.card+bonus
  bound : controls P q t h X a (w+1)
  pay : P.s 0 + saved + m + P.bidD q t h w =
    BidFirst.cost P q t h X a + l*P.Gᶜ.card + (P.Gᶜ ∩ owners X).card

structure AdjustedTransfer (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (r : ℕ) (a : ℝ) (saved bonus l w m : ℕ) : Prop extends
    AdjustedFunded P q t h X r a saved bonus l w m where
  cap : m ≤ (P.Gᶜ ∩ owners X).card

theorem Transfer.toAdjusted (T : Transfer P q t h X r a l w m) :
    AdjustedTransfer P q t h X r a 0 0 l w m :=
  ⟨⟨by simpa using T.stock,T.bound,by simpa using T.pay⟩,T.cap⟩

theorem AdjustedFunded.limit (T : AdjustedFunded P q t h X r a saved bonus l w m)
    (E : P.Event q t h X i j r) : w ≤ q := by
  have := T.stock
  have := E.bound
  omega

end Selection
end EFX.Board
