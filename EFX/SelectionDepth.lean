import EFX.NoDiscount

/-! The integral F-bid depth, expressed directly in the normalized real rows. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r x y z : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d u : ι}

variable {n l : ℕ}

def bidD (P : Board ι) (q : ℕ) (t h : ℝ) (z : ℕ) : ℕ :=
  ⌊P.bidH q t h z + ((⌈h⌉₊ : ℝ) - h)⌋₊

namespace Event
variable (E : P.Event q t h X i j r)
include E

theorem bidD_ge : n ≤ P.bidD q t h z ↔ target h n ≤ P.bidH q t h z := by
  have nn := add_nonneg (E.bidH_nn z) (sub_nonneg.mpr (Nat.le_ceil h))
  rw [bidD,Nat.le_floor_iff nn,target]
  constructor <;> intro u <;> linarith only [u]

theorem bidD_hit : n ≤ P.bidD q t h z ↔ reaches P q t h (target h n) z :=
  E.bidD_ge.trans E.bidH_reaches.symm

theorem bidD_lower (z : ℕ) : target h (P.bidD q t h z) ≤ P.bidH q t h z :=
  E.bidD_ge.mp le_rfl

theorem bidD_upper (z : ℕ) : P.bidH q t h z < target h (P.bidD q t h z+1) :=
  lt_of_not_ge fun e => Nat.not_succ_le_self _ (E.bidD_ge.mpr e)

theorem bidD_le (z : ℕ) : P.bidD q t h z ≤ z := by
  have lo := E.bidD_lower z
  unfold target at lo
  have small : (P.bidD q t h z : ℝ) < (z : ℝ) + 1 := by
    linarith only [lo,E.bidH_le z,ceilGap E]
  exact Nat.le_of_lt_succ (show P.bidD q t h z < z+1 by exact_mod_cast small)

theorem bidD_zero : P.bidD q t h 0 = 0 := Nat.eq_zero_of_le_zero (E.bidD_le 0)

theorem bidD_mono (le : x ≤ y) : P.bidD q t h x ≤ P.bidD q t h y :=
  E.bidD_ge.mpr ((E.bidD_lower x).trans (E.bidH_inc le).1)

theorem bidD_inc (le : x ≤ y) : P.bidD q t h y + x ≤ P.bidD q t h x + y := by
  have lo := E.bidD_lower y
  have hi := E.bidD_upper x
  rw [target,Nat.cast_add,Nat.cast_one] at hi
  rw [target] at lo
  have m : (P.bidD q t h y : ℝ) + x < (P.bidD q t h x : ℝ) + y + 1 := by
    linarith only [lo,hi,(E.bidH_inc le).2]
  exact Nat.le_of_lt_succ
    (show P.bidD q t h y + x < P.bidD q t h x + y + 1 by exact_mod_cast m)

theorem bidD_step (z : ℕ) : P.bidD q t h z ≤ P.bidD q t h (z+1) ∧
    P.bidD q t h (z+1) ≤ P.bidD q t h z + 1 := by
  exact ⟨E.bidD_mono (Nat.le_succ _),by have := E.bidD_inc (show z ≤ z+1 by omega); omega⟩

theorem bidD_choose (pos : 0 < n) (reach : n ≤ P.bidD q t h z) :
    ∃ y : ℕ, n ≤ y ∧ y ≤ z ∧ P.bidD q t h y = n ∧
      P.bidH q t h (y-1) < target h n ∧ target h n ≤ P.bidH q t h y := by
  have ask : ∃ y, n ≤ P.bidD q t h y := ⟨z,reach⟩
  let y := Nat.find ask
  have ge : n ≤ P.bidD q t h y := Nat.find_spec ask
  have ny := ge.trans (E.bidD_le y)
  have prev : P.bidD q t h (y-1) < n := lt_of_not_ge fun ok =>
    (Nat.not_le_of_lt (show y-1 < y by omega)) (Nat.find_min' ask ok)
  have up := (E.bidD_step (y-1)).2
  rw [Nat.sub_add_cancel (show 1 ≤ y by omega)] at up
  exact ⟨y,ny,Nat.find_min' ask reach,by omega,
    lt_of_not_ge (fun ok => prev.not_ge (E.bidD_ge.mpr ok)),E.bidD_ge.mp ge⟩

end Event
end EFX.Board
