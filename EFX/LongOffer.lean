import EFX.LongData

/-! Generic entry to the many-C case with a first full G layer. -/
noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Y : Allocation ι} {A B : ι → ℕ}


def gslot (X : ι → Jump.Pick) (A B : ι → ℕ) (k : ℕ) (u : ι) :=
  if X u = none then cb k else ab (A u) (B u + k)

def bareCount (Y : Allocation ι) (u : ι) : ℕ := if Y u 0 = 0 then 1 else 0

def regularF (h : ℝ) (d w n : ℕ) (V : Bundle) :=
  (∃ z, z+n ≤ w ∧ V = ab (⌈h⌉₊-d) z) ∨
  (∃ z, z+n+d ≤ w ∧ V = ab ⌈h⌉₊ z)

structure LongOffer (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (w n : ℕ) (A B : ι → ℕ) (Y : Allocation ι) : Prop where
  bound : controls P q t h X a (w+1)
  size : w + P.G.card ≤ q
  more : n ≤ w
  count : P.G.card ≤ ∑ u, bareCount Y u
  gslot : ∀ v ∈ P.G, Y v = Excess.gslot X A B 1 v
  fslot : ∀ v ∉ P.G, regularF h (P.bidD q t h w) w n (Y v) ∨
    ∃ x y, x+y ≤ 1 ∧ Y v = pair x y
  safe : ∀ u v, Safe P u (BidFirst.bill P u (Y u)) (Y v)
  floorF : ∀ u ∉ P.G, h+P.surplus q t h u ≤ BidFirst.bill P u (Y u)
  floorG : ∀ u ∈ P.G, h+net P q t h X a u + P.rho u ≤ BidFirst.bill P u (Y u)
  ordinary : ∀ u ∈ P.G, X u ≠ none → 0 < B u
  ready : ∀ v ∈ P.G, X v ≠ none → A v = 0 → B v = q+1 ∧
    ∀ u ∈ P.G, X u ≠ none → ((q : ℝ)+1+1)*P.rho u ≤ BidFirst.bill P u (Y u)
  full : ∀ k : ℕ, 1 ≤ k → k*P.G.card ≤ n → ∀ u ∉ P.G, ∀ v ∈ P.G, X v ≠ none →
    Safe P u (h+P.surplus q t h u) (ab (A v) (B v+(k+1)))
  bare : ∀ k : ℕ, 1 ≤ k → (k-1)*P.G.card < n → ∀ u ∉ P.G, ∀ v ∈ P.G, X v ≠ none →
    A v = 0 → Safe P u (h+P.surplus q t h u) (ab (A v) (B v+(k+1)))

end EFX.Board.Selection.Excess

