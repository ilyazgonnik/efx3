import EFX.TransferEnd

noncomputable section
namespace EFX.Board.Selection
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r m : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v : ι}

structure Adjusted (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (saved bonus m : ℕ) (Y : Allocation ι) : Prop where
  A : (∑ i ∈ P.G, Y i 0)+m+saved = ∑ i, height P q t h X a i
  B : (∑ i ∈ P.G, Y i 1) = Jump.B P.G q X + P.G.card + bonus
  C : (∑ i ∈ P.G, Y i 2) = (P.G ∩ owners X).card
  own : ∀ i ∈ P.G, h+net P q t h X a i + P.rho i - 1 ≤ BidFirst.bill P i (Y i)
  full : m = 0 → ∀ i ∈ P.G, h+net P q t h X a i + P.rho i ≤ BidFirst.bill P i (Y i)
  guard : ∀ i ∈ P.G, ∀ j ∈ P.G, Safe P i (BidFirst.bill P i (Y i)) (Y j)
  outer : ∀ i ∉ P.G, ∀ L : ℝ, h+P.surplus q t h i ≤ L →
    (m+bonus < (positiveG P q t h X a).card → (⌈h⌉₊:ℝ)-q+ell q h a+q*P.rho i ≤ L) →
    ∀ j ∈ P.G, Safe P i L (Y j)

theorem LayerG.toAdjusted {Y : Allocation ι} (H : LayerG P q t h X a m Y) :
    Adjusted P q t h X a 0 0 m Y :=
  ⟨H.A,H.B,H.C,H.own,H.full,H.guard,H.outer⟩

end EFX.Board.Selection
