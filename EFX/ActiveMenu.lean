import EFX.BidFirstSafe

/-! Conditions on G bases used by the F-bidder construction. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z n l : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}
open Dense

def activeBase (B : ι → ℕ) (C : Finset ι) (k : ι) : Bundle :=
  if k ∈ C then cb (B k) else ab 0 (B k)

def activeCost (P : Board ι) (h : ℝ) (X : ι → Jump.Pick) (π : ι → ℝ) :=
  (P.Gᶜ \ owners X).card * ⌈h⌉₊ + ∑ k ∈ P.G, ⌈h - π k⌉₊

structure ActiveMenu (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (B : ι → ℕ) (C : Finset ι) (π S : ι → ℝ) : Prop where
  sub : C ⊆ P.G
  copies : C.card = (P.G ∩ owners X).card
  outside : ∀ k ∉ P.G, S k = P.surplus q t h k
  more : ∀ k, net P q t h X a k ≤ S k
  disc : ∀ k ∈ P.G, a ≤ S k
  ordinary : ∀ k ∈ P.G, k ∉ C → q ≤ B k ∧ (B k : ℝ)-a ≤ π k
  mixed : ∀ k ∈ C, h + B k ≤ π k
  own : ∀ k ∈ P.G, BidFirst.bill P k (activeBase B C k) = π k + S k
  bare : ∀ u k, k ∈ P.G → Safe P u (h + S u) (activeBase B C k)
  step : ∀ u k, k ∈ P.G → ∀ x : ℕ,
    Safe P u (π k + (x : ℝ) + S u) (activeBase B C k + parcel (x+1) 0)

end EFX.Board
