import EFX.BidFirstSecond

/-! From the end of the F ladder to the first common F level. -/
noncomputable section
namespace EFX.Board.Ladder
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}
variable (L : P.Ladder q t h X i j r a p d)
include L

theorem second_range (lo : L.endA < P.s 0) (hi : P.s 0 ≤ L.finalA) :
    h - (⌊h⌋₊ : ℝ) < L.omega ∧ ⌈h⌉₊ = ⌊h⌋₊+1 ∧
    ∃ m : ℕ, 0 < m ∧ m < L.fset.card ∧
      P.s 0 + (L.height+1) + m = L.fset.card * ⌈h⌉₊ + L.extras h := by
  unfold endA at lo
  split at lo
  · rename_i short
    obtain ⟨sge,late⟩ := short
    have room : L.height+1 ≤ ⌊h⌋₊ := (short_depth L late).le.trans (L.bound.trans (floor_ge L))
    have bill : ⌈h-p⌉₊ ≤ ⌊h⌋₊ - (L.height+1) := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub room,Nat.cast_add,Nat.cast_one]
      linarith only [L.p_eq,late]
    have roll : (L.fset.card-1)*⌈h⌉₊+⌈h⌉₊ = L.fset.card*⌈h⌉₊ := by
      rw [← Nat.succ_mul,show (L.fset.card-1).succ=L.fset.card by omega]
    unfold finalA at hi
    unfold lastA at lo
    have frac : ⌈h⌉₊ = ⌊h⌋₊+1 := by
      have upper : ⌈h⌉₊ ≤ ⌊h⌋₊+1 := by
        apply Nat.ceil_le.mpr
        rw [Nat.cast_add,Nat.cast_one]
        exact (Nat.lt_floor_add_one h).le
      have lower : ⌊h⌋₊ ≤ ⌈h⌉₊ := by
        exact_mod_cast (Nat.floor_le (zero_le_one.trans (P.unit.trans L.floor))).trans (Nat.le_ceil h)
      by_contra not_eq
      have eq : ⌈h⌉₊ = ⌊h⌋₊ := by omega
      rw [eq] at roll hi
      omega
    have add : L.fset.card*⌈h⌉₊ = L.fset.card*⌊h⌋₊+L.fset.card := by rw [frac,Nat.mul_succ]
    let m := L.fset.card*⌈h⌉₊ + L.extras h - (P.s 0 + (L.height+1))
    exact ⟨late,frac,m,by unfold m; omega,by unfold m; omega,by unfold m; omega⟩
  exact (hi.not_gt lo).elim

theorem crossings (lo : L.endA < P.s 0)
    (hi : P.s 0 < L.fset.card*⌈h⌉₊ + L.extras h) (cap : r ≤ P.s 2 + 1) :
    Solvable P.v P.s := by
  by_cases large : L.finalA < P.s 0
  · exact L.first_regular large hi cap
  obtain ⟨late,frac,m,more,fewer,eq⟩ := L.second_range lo (le_of_not_gt large)
  obtain ⟨z,b,zr,depth,sel⟩ := BidFirst.late_bid L late
  exact BidFirst.second (l:=0) L late frac sel depth more fewer (by simpa using eq)
    (by rw [zero_mul]; omega) (by omega)

end EFX.Board.Ladder
