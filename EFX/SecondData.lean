import EFX.TransferData
import EFX.SecondReserve

/-! A second crossing may start right after the F ladder or after
one or more reserved layers. The integer bid interval is enough to
recover the non-integrality and the strict depth comparison. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

open Selection

structure Frame (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (a : ℝ) (l w b m : ℕ) : Prop where
  toEvent : P.Event q t h X i j r
  first_support : Support P q t h X a
  S : Second P q t h X r a l w b m
  reserve : ∀ u ∉ P.G, ell q h a ≤ (q : ℝ)*(1-P.rho u) + P.surplus q t h u
  save : 1 + P.bidH q t h (r-1) ≤ (r : ℝ)-a

namespace Frame
variable (L : Frame P q t h X i j r a l w b m)

def low (L : Frame P q t h X i j r a l w b m) (u : ι) :=
  (if u ∈ P.G then h else (⌊h⌋₊ : ℝ)) + net P q t h X a u

include L

theorem floor_ge : q ≤ ⌊h⌋₊ := Nat.le_floor L.toEvent.book.base_le
theorem floorR : (q : ℝ) ≤ ⌊h⌋₊ := by exact_mod_cast L.floor_ge
theorem floor : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le (zero_le_one.trans (P.unit.trans L.toEvent.floor))
theorem net_nn (u : ι) : 0 ≤ net P q t h X a u := L.first_support.nn u
theorem full : ⌈h⌉₊ = ⌊h⌋₊ + 1 := by
  have bound : ⌈h⌉₊ ≤ ⌊h⌋₊+1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one h).le
  have e := L.S.lower
  rw [target,Nat.cast_succ] at e
  have gt : (⌊h⌋₊ : ℝ) < (⌈h⌉₊ : ℝ) := by linarith only [L.floor,L.S.upper,e]
  exact le_antisymm bound (show ⌊h⌋₊ < ⌈h⌉₊ by exact_mod_cast gt)

theorem late : (b : ℝ)+h-⌊h⌋₊ < P.bidH q t h (w-1) := by
  have e := L.S.lower
  rw [target,L.full,Nat.cast_succ,Nat.cast_succ] at e
  linarith only [e]

theorem width : w ≤ q := by have := L.S.stock; have := L.toEvent.bound; omega
theorem depth : b+1 < w := by
  have e := L.toEvent.bidH_le (w-1)
  have lt : (b : ℝ) < ((w-1 : ℕ) : ℝ) := by linarith only [L.late,L.floor,e]
  have k : b < w-1 := by exact_mod_cast lt
  omega

theorem room : b ≤ ⌊h⌋₊ := by have := L.depth; have := L.width; have := L.floor_ge; omega

theorem F (f : u ∉ P.G) :
    ((w : ℝ)-1)*P.rho u < (b : ℝ)+1 + net P q t h X a u := by
  have e := L.toEvent.bidH_ge (w-1) f
  rw [Nat.cast_sub (by have := L.S.pos; omega),Nat.cast_one] at e
  rw [netF _ _ _ _ _ f]
  linarith only [e,L.S.upper]

theorem G (g : u ∈ P.G) :
    (w : ℝ)*P.rho u < (b : ℝ)+2 + net P q t h X a u := by
  have e := L.S.bound.weak L.toEvent (by have := L.S.pos; omega) (le_refl w) g
  linarith only [e,L.S.upper]

theorem lower_floor_one (u : ι) : P.R u ≤ L.low u := by
  by_cases g : u ∈ P.G
  · rw [low,if_pos g]
    exact L.first_support.one L.toEvent _
  rw [low,if_neg g,P.outside g]
  linarith only [L.floorR,L.toEvent.book.one,L.net_nn u]

theorem late_bid :
    ∃ z d, z < w ∧ b < z ∧ Selected P q t h X a b d z ∧
      ∀ y, 0 < y → y < z → ¬ reaches P q t h b y := by
  have reach : reaches P q t h b (w-1) := L.toEvent.bidH_reaches.mpr
    (by linarith only [L.late,L.floor])
  obtain ⟨z,d,zr,sel,min⟩ := select (L.S.bound.down (Nat.sub_le _ _)) reach
    (Nat.cast_nonneg _) (by have := L.S.pos; omega)
  refine ⟨z,d,by have := L.S.pos; omega,?_,sel,min⟩
  have mt := sel.meets
  have fr := sel.donor
  have e := mul_le_mul_of_nonneg_left (rhoF fr) (Nat.cast_nonneg z (α := ℝ))
  by_contra! zle
  have zH : (z : ℝ) ≤ b := by exact_mod_cast zle
  have eq : P.rho d = 1 := by
    apply le_antisymm (rhoF fr)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < z by exact_mod_cast sel.positive)
    linarith only [mt,L.net_nn d,zH]
  have g := L.F fr
  have step : (b : ℝ)+1+1 ≤ w := by exact_mod_cast L.depth
  rw [eq] at g mt
  linarith only [mt,g,step,zH]

end Frame
end EFX.Board.BidFirst.Shifted
