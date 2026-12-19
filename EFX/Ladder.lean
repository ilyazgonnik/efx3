import EFX.ReserveSlot

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

/-- An F offer after adjusting the price of the lower G positions. -/
structure Ladder (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (a p : ℝ) (d : ι) : Prop extends P.Event q t h X i j r where
  many : 2 ≤ r
  donor : d ∉ P.G
  price : P.mixedBid q t h r d = p
  top : ∀ l ∉ P.G, P.mixedBid q t h r l ≤ p
  disc : 0 ≤ a
  save : (q : ℝ) - r + p ≤ q - a
  insideTop : ∀ l ∈ P.G, P.mixedBid q t h r l ≤ p + (if X l = some false then a else 0)
  slack : ∀ l ∈ P.G, X l ≠ some false → (q : ℝ)*(P.rho l-1)+a ≤ P.surplus q t h l
  exactLast : q = r → (∃ l ∈ P.G, X l = some false) → (q : ℝ) - a = p

end EFX.Board
