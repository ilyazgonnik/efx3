import EFX.BridgeEarly
import EFX.BridgeTransfer
import EFX.BridgeNear

/-!
The low-stock bridge. The early regime uses the largest ordinary F ratio
as the sole comparison price. The thin strip beneath the transfer point
uses the same minimum-price placement of B, with a different A seed.

Here q counts ordinary layers, r is the jump deficit, and z is the
remaining B after filling all ordinary G slots to q+1. For s ordinary
F agents, v their largest B/A ratio, the low threshold gives both
A + z v < q s and A + mixedBid(z,l) < q s for every l.
The outside bidder w maximizes this bid among the agents who are not
ordinary F. The transfer gives w exactly a copies of A and z of B,
where a rounds q minus its bid up to the nearest integer.
The second rounding b = ceil((z-1)v) sets the transfer inventory
X = (a+b)s-b. The last open band is X-s < A < X.
In this band a maximizer of v starts at height a, while every other
ordinary F agent starts at a+b or a+b-1. Lemma Fill.dominates shows
that greedy placement on these seeds pays q copies of B even in the
rounding regime q v > a+b-1.
-/
noncomputable section
namespace EFX
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Board.Bridge

theorem closeLow : CloseLow ι := by
  intro P Z p q t h X i j r m I _ H M low
  obtain ⟨d,z,v,U⟩ := low_data I H.toLater M low
  by_cases late : Late P q X z v
  · by_cases single : z = 1
    · exact U.one late single
    have many : 2 ≤ z := by have := U.left; omega
    obtain ⟨w,a,b,D⟩ := gate_exists U
    rcases lt_or_ge q (a+b) with above|cap
    · exact D.high late above
    rcases le_or_gt ((a+b)*(F P X).card) (P.s 0+b) with cross|below
    · exact D.move many cross
    rcases le_or_gt (P.s 0+(F P X).card+b) ((a+b)*(F P X).card) with far|near
    · exact D.far late many cap far
    exact D.near late many cap near below
  exact U.early (lt_of_not_ge late)

end EFX
