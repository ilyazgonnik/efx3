import EFX.FundedTargets
import EFX.PromotePlan

noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w y m e l : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Y : Allocation ι} {Z V : Finset ι}

variable {saved bonus : ℕ}

theorem AdjustedFunded.solve (T : AdjustedFunded P q t h X r a saved bonus l w m)
    (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (round : ∀ u ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u)
    (room : m+bonus ≤ (positiveG P q t h X a).card)
    (low : a=0 ∨ ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ (w:ℝ)-a + BidFirst.net P q t h X a u)
    (mk : ∀ s, s+bonus ≤ (positiveG P q t h X a).card →
      ∃ Y, Adjusted P q t h X a saved bonus s Y) : Solvable P.v P.s := by
  obtain ⟨s,b,y,d,eq,small,D⟩ := T.plan E S round room low
  obtain ⟨Y,G⟩ := mk s small
  exact D.realize (l := l) E S G (by have := T.pay; omega) T.stock

theorem Transfer.complete (T : Transfer P q t h X r a l w m)
    (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (high : (q:ℝ)+1 ≤ h+a)
    (round : ∀ u ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u)
    (small : m ≤ (positiveG P q t h X a).card)
    (low : a=0 ∨ ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ (w:ℝ)-a + BidFirst.net P q t h X a u) :
    Solvable P.v P.s := by
  refine T.toAdjusted.toAdjustedFunded.solve E S round small low ?_
  intro s le
  obtain ⟨Y,G⟩ := makeLayer E S high s le
  exact ⟨Y,G.toAdjusted⟩

end EFX.Board.Selection
