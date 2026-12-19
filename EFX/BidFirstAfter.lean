import EFX.BidFirstFinish

/-! Capacity of either crossing in the layers beyond the F ladder. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z n l : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

theorem BidFirst.reaches.ge (E : P.Event q t h X i j r)
    (hit : reaches P q t h (target h n) z) : n ≤ z := by
  obtain ⟨b,f,e⟩ := hit
  unfold target at e
  have zn : (n : ℝ) < (z : ℝ)+1 := by
    linarith only [e,ceilGap E,P.surplus_nn q t h b,
      mul_le_mul_of_nonneg_left (rhoF f) (Nat.cast_nonneg z (α := ℝ))]
  have nz : n < z+1 := by exact_mod_cast zn
  exact Nat.le_of_lt_succ nz

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)
include L

theorem first_capacity
    (A : P.s 0 + n = L.fset.card*⌈h⌉₊ + L.extras h + l*P.Gᶜ.card)
    (pos : 0 < n) (rbd : 1 ≤ r - l*P.G.card)
    (reach : reaches P q t h (target h n) (r - l*P.G.card))
    (cap : r ≤ n + l*P.G.card + P.s 2) : Solvable P.v P.s := by
  refine L.first_crossing A pos rbd reach ?_
  intro z _ hit
  have := hit.ge L.toEvent
  omega

theorem after_end (lo : L.endA < P.s 0)
    (hi : P.s 0 < L.fset.card*⌈h⌉₊ + L.extras h) (no : ¬ Solvable P.v P.s) :
    L.fset.card*⌈h⌉₊ + L.extras h - P.s 0 + P.s 2 < r := by
  apply lt_of_not_ge
  intro cap
  apply no
  by_cases large : L.finalA < P.s 0
  · have eq := Nat.add_sub_of_le hi.le
    exact L.first_capacity (l := 0) (n := L.fset.card*⌈h⌉₊ + L.extras h - P.s 0)
      (by simpa using eq) (Nat.sub_pos_of_lt hi) (by simpa using L.pos)
      (by simpa using L.first_target _ large eq) (by simpa using cap)
  obtain ⟨late,frac,m,more,fewer,eq⟩ := L.second_range lo (le_of_not_gt large)
  obtain ⟨z,b,zr,depth,sel⟩ := BidFirst.late_bid L late
  have aux : r ≤ z + m + 0*P.G.card + P.s 2 := by rw [zero_mul]; omega
  exact BidFirst.second (l:=0) (m:=m) L late frac sel depth more fewer (by simpa using eq)
    (by rw [zero_mul]; omega) aux

end Ladder
end EFX.Board
