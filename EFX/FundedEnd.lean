import EFX.FundedTargets
import EFX.FundedPlan

noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w y m e l : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Y : Allocation ι} {Z V : Finset ι}

theorem Spread.solve (T : Spread P q t h X r a l w b e)
    (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (high : (q:ℝ)+1 ≤ h+a)
    (round : ∀ u ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u) :
    Solvable P.v P.s := by
  obtain ⟨Y,G⟩ := makeLayer E S high 0 (Nat.zero_le _)
  obtain ⟨y,d,D⟩ := T.plan E round
  exact Plan.realize (l := l) (m := 0) (bonus := 0) D E S G.toAdjusted (by simpa using T.pay) (by simpa using T.stock)

theorem Transfer.solve (T : Transfer P q t h X r a l w m)
    (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (high : (q:ℝ)+1 ≤ h+a)
    (round : ∀ u ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u)
    (small : m ≤ (positiveG P q t h X a).card)
    (guard : target h (P.bidD q t h w) ≤ P.bidH q t h (w-1)) : Solvable P.v P.s := by
  obtain ⟨Y,G⟩ := makeLayer E S high m small
  have wq : w ≤ q := by have := T.stock; have := E.bound; omega
  obtain ⟨y,d,D⟩ := guarded_plan (m := m) T.bound wq E S round guard
  exact Plan.realize (l := l) (m := m) (bonus := 0) D E S G.toAdjusted (by simpa using T.pay) (by simpa using T.stock)

end EFX.Board.Selection
