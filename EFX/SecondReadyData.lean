import EFX.LongState
import EFX.LongAppend

/-! End of an incomplete B layer. T is the set of G positions
that receive the last B before any transfer back from F. -/
noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {D : Layout ι} {T : Finset ι} {Y Z : Allocation ι}

def weight (P : Board ι) (x : Bundle) : ℕ :=
  (if x 0 = 0 ∨ x 2 = 0 then P.Gᶜ.card + 1 else 0) +
    (if 0 < x 1 ∨ 0 < x 2 then 1 else 0)

def base (P : Board ι) (q : ℕ) (t h : ℝ) (u : ι) : ℝ :=
  (⌊h⌋₊ : ℝ) + P.surplus q t h u

def protectF (P : Board ι) (q : ℕ) (t h : ℝ) (d u : ι) : ℝ :=
  max (base P q t h u) (if u = d ∨ h ≤ P.K u then 0 else base P q t h u + P.rho u)

def titles (P : Board ι) (Y : Allocation ι) : Finset ι :=
  P.Gᶜ.filter fun u => 0 < Y u 2

def tiny (P : Board ι) (q : ℕ) (t h : ℝ) (d : ι) (A : Bundle) :=
  (A 1 = 0 ∨ BidFirst.bill P d A < (⌊h⌋₊ : ℝ)+P.rho d) →
    ∀ v ∉ P.G, Safe P v (base P q t h v) A

structure CoverG (P : Board ι) (D : Layout ι) (q : ℕ) (t h : ℝ)
    (k : ℕ) (T : Finset ι) : Prop where
  sub : T ⊆ P.G
  inside : ∀ u ∈ P.G, ∀ v ∈ P.G, Safe P u
    (BidFirst.bill P u (addB (D.base k) T u)) (addB (D.base k) T v)
  guard : ∀ u ∉ P.G, ∀ v ∈ P.G,
    D.base k v = cb k ∨ Covered P D.layers u v (base P q t h u) (D.base (k+1) v)

structure Final (P : Board ι) (D : Layout ι) (q : ℕ) (t h : ℝ)
    (d : ι) (k n : ℕ) (T : Finset ι) (Y : Allocation ι) : Prop where
  proper : Proper P D
  initial : D.initial = 0
  limit : D.limit ≤ ⌊h⌋₊
  protect : ∀ u ∉ P.G, protectF P q t h d u ≤ D.floor u
  weight_eq : D.weight = weight P
  many : P.Gᶜ.card * (P.Gᶜ.card+1) + (P.G \ T).card + 1 ≤ D.count
  price : ∀ u ∉ P.G, h ≤ P.K u → base P q t h u ≤ P.K u
  free : ∀ u ∉ P.G, P.K u < h → P.surplus q t h u = 0
  shape : ∀ j ≤ D.fuel, ∀ A, D.shape j A → A 2 = 0 ∧ tiny P q t h d A
  guard : CoverG P D q t h k T
  A : supply Y 0 + D.layers*P.Gᶜ.card = P.s 0
  B : supply Y 1 + (D.fuel-n) + D.layers*P.G.card = P.s 1
  C : supply Y 2 = P.s 2

end EFX.Board.Selection.Last
