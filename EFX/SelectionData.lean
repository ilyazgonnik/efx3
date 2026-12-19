import EFX.SelectionDepth
import EFX.BidFirstAfter

/-! Stock conditions used after selecting the number of layers. The deficit
may be negative, so the tests keep both sides of each stock balance. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}


namespace Selection

def positiveG (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) :=
  P.G.filter fun u => 0 < height P q t h X a u

structure Mode (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (a : ℝ) : Prop extends P.Event q t h X i j r where
  support : Support P q t h X a
  first : ∀ z : ℕ, z ≤ r → (z < r ∨ P.s 0 < cost P q t h X a ∨
    ¬∃ u ∈ P.G, X u = some false) → controls P q t h X a z
  free : cost P q t h X a ≤ P.s 0 → a = 0

structure Shift (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (r : ℕ) (a : ℝ) (l R : ℕ) : Prop where
  pos : 0 < R
  stock : r = R + l*P.G.card
  afford : cost P q t h X a + l*P.Gᶜ.card ≤ P.s 0 + P.bidD q t h R
  stop : P.G.card < R →
    P.s 0 + P.bidD q t h (R-P.G.card) < cost P q t h X a + l*P.Gᶜ.card + P.Gᶜ.card

structure Partial (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (r : ℕ) (a : ℝ) (l n y b : ℕ) : Prop where
  pos : 0 < n
  yp : 0 < y
  lower : P.bidH q t h (y-1) < target h n
  upper : target h n ≤ P.bidH q t h y
  bound : controls P q t h X a (y+b)
  stock : r = y+l*P.G.card+b
  more : P.s 2 < b
  small : b ≤ P.G.card
  pay : P.s 0 + n = cost P q t h X a + l*P.Gᶜ.card

structure Second (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (r : ℕ) (a : ℝ) (l w b m : ℕ) : Prop where
  pos : 2 ≤ w
  stock : r = w+l*P.G.card
  bound : controls P q t h X a w
  more : 0 < m
  room : m < (P.Gᶜ \ owners X).card
  pay : P.s 0 + (b+1) + m = cost P q t h X a + l*P.Gᶜ.card
  lower : target h (b+1) < P.bidH q t h (w-1)
  upper : P.bidH q t h (w-1) < (b : ℝ)+1

structure Between (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (r : ℕ) (a : ℝ) (l w : ℕ) : Prop where
  pos : 0 < w
  stock : r = w+P.G.card+l*P.G.card
  bound : controls P q t h X a (w+1)
  afford : cost P q t h X a + l*P.Gᶜ.card ≤ P.s 0 + P.bidD q t h w
  stop : P.s 0 + P.bidD q t h w < cost P q t h X a + l*P.Gᶜ.card + P.Gᶜ.card
  remaining : P.s 0 < cost P q t h X a + l*P.Gᶜ.card →
    cost P q t h X a + l*P.Gᶜ.card + P.s 2 < P.s 0 + w + P.G.card

structure Transfer (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (r : ℕ) (a : ℝ) (l w m : ℕ) : Prop extends Between P q t h X r a l w where
  cap : m ≤ (P.Gᶜ ∩ owners X).card
  pay : P.s 0 + m + P.bidD q t h w =
    cost P q t h X a + l*P.Gᶜ.card + (P.Gᶜ ∩ owners X).card

structure Spread (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (r : ℕ) (a : ℝ) (l w b e : ℕ) : Prop extends Between P q t h X r a l w where
  depth : b = P.bidD q t h w ∨ b+1 = P.bidD q t h w
  room : e < (P.Gᶜ \ owners X).card
  pay : P.s 0 + b =
    cost P q t h X a + l*P.Gᶜ.card + (P.Gᶜ ∩ owners X).card + e
  lower : (b : ℝ) ≤ P.bidH q t h w
  upper : P.bidH q t h (w-1) ≤ target h (b+1)

structure Paid (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (r l R : ℕ) : Prop where
  pos : 0 < R
  small : R ≤ P.G.card
  stock : r = R+l*P.G.card
  pay : P.originalCost q t h X + l*P.Gᶜ.card ≤ P.s 0

end Selection
end EFX.Board
