import EFX.SecondReserve
import EFX.ExcessData

/-! Circulation in F between successive complete layers of B on G. -/
noncomputable section
namespace EFX.Board.Selection.Flow
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {k n e z p x y w q : ℕ} {u v b : ι} {X Y : Allocation ι}


structure Layout (ι : Type) where
  layers : ℕ
  initial : ℕ
  fuel : ℕ
  limit : ℕ
  floor : ι → ℝ
  base : ℕ → Allocation ι
  shape : ℕ → Bundle → Prop
  weight : Bundle → ℕ
  count : ℕ

variable {D : Layout ι}

def Pay (P : Board ι) (k : ℕ) (Y : Allocation ι) :=
  ∀ u ∉ P.G, P.K u + (k : ℝ)*P.rho u ≤ BidFirst.bill P u (Y u)

def Both (D : Layout ι) (k n : ℕ) (A : Bundle) :=
  D.shape n A ∨ ∃ x y : ℕ, x+y ≤ k ∧ A = Excess.pair x y

def Sum (P : Board ι) (D : Layout ι) (Y : Allocation ι) :=
  ∑ u ∈ P.Gᶜ, D.weight (Y u)

structure Time (P : Board ι) (D : Layout ι) (k n : ℕ) : Prop where
  low : D.initial ≤ k
  spent : (k-D.initial)*P.G.card ≤ n
  cap : n ≤ D.fuel

structure State (P : Board ι) (D : Layout ι) (k n : ℕ) (Y : Allocation ι) : Prop
    extends Time P D k n where
  safe : ∀ u v, Covered P D.layers u v (BidFirst.bill P u (Y u)) (Y v)
  exactG : ∀ u ∈ P.G, Y u = D.base k u
  active : ∀ u ∉ P.G, Both D k n (Y u)
  paid : ∀ u ∉ P.G, D.floor u ≤ BidFirst.bill P u (Y u)
  count : D.count ≤ Sum P D Y

structure Rules (P : Board ι) (D : Layout ι) : Prop where
  live : P.Gᶜ.Nonempty
  inner : P.G.Nonempty
  cap : D.initial + D.fuel ≤ D.limit
  floorF : ∀ u ∉ P.G, (D.limit : ℝ) ≤ D.floor u
  floorG : ∀ k n, Time P D k n → ∀ u ∈ P.G,
    (D.limit : ℝ)*P.rho u ≤ BidFirst.bill P u (D.base k u) ∧
    P.K u + (k : ℝ)*P.rho u ≤ BidFirst.bill P u (D.base k u)
  grow : ∀ A, D.weight A ≤ D.weight (A + single 1)
  persist : ∀ n m, n ≤ m → ∀ A, D.shape n A → D.shape m A
  ordinary : ∀ k n, Time P D k n → n < D.fuel → ∀ A, D.shape n A →
    A 2 = 0 ∧ D.shape (n+1) (A + single 1) ∧
      ∀ u ∈ P.G, Safe P u (BidFirst.bill P u (D.base k u)) (A + single 1)
  increment : ∀ k, ∀ u ∈ P.G, D.base (k+1) u = D.base k u + single 1
  upper : ∀ k n, Time P D k n → n + P.G.card ≤ D.fuel → ∀ v ∈ P.G,
    D.base k v = cb k ∨ (∀ u ∉ P.G,
      Covered P D.layers u v (D.floor u) (D.base (k+1) v))

def Stop (P : Board ι) (D : Layout ι) (k n : ℕ) (Y : Allocation ι) :=
  n = D.fuel ∨ (n + P.G.card > D.fuel ∧ Pay P k Y)

end EFX.Board.Selection.Flow

