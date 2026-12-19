import EFX.SelectionData
import EFX.Tint

/-! No discount is needed at the original cost. At lower inventories,
failure already at the unshifted bid puts us at a second crossing. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}


namespace Selection

theorem cost_mono (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (nn : 0 ≤ a) :
    P.originalCost q t h X ≤ BidFirst.cost P q t h X a := by
  rw [← original_cost]
  unfold BidFirst.cost
  refine Nat.add_le_add_left (Finset.sum_le_sum ?_) _
  intro v _
  unfold BidFirst.height
  split
  · refine Nat.ceil_mono (sub_le_sub_left ?_ _)
    unfold rate
    split
    · exact sub_le_sub_left nn _
    exact le_rfl
  exact le_rfl

variable (L : P.Ladder q t h X i j r a p d)
include L

theorem low_mode (low : P.s 0 < P.originalCost q t h X) : Mode P q t h X i j r a := by
  refine ⟨L.toEvent,L.first_support,fun _ le _ => L.first_controls le,?_⟩
  intro paid
  exact (low.not_ge ((cost_mono P q t h X L.disc).trans paid)).elim

theorem high_mode (paid : P.originalCost q t h X ≤ P.s 0) (no : ¬ Solvable P.v P.s) :
    Mode P q t h X i j r 0 := by
  refine ⟨L.toEvent,L.plain_support,?_,fun _ => rfl⟩
  intro v le cases
  apply L.original_controls paid no
  rcases cases with small|lt|none
  · exact Or.inl small
  · rw [original_cost] at lt
    exact (lt.not_ge paid).elim
  exact Or.inr ⟨le,none⟩

theorem high_width (reg : P.Regular q t h) (paid : P.originalCost q t h X ≤ P.s 0)
    (no : ¬ Solvable P.v P.s) : (q : ℝ)+1 < h := by
  apply lt_of_not_ge
  intro unit
  have strict : (q : ℝ) < h := lt_of_le_of_ne L.hq (reg.nonint q).symm
  have many : q+1 ≤ ⌈h⌉₊ :=
    show q < ⌈h⌉₊ by exact_mod_cast strict.trans_le (Nat.le_ceil h)
  apply no
  apply L.toEvent.unit_left unit
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ many).trans ((Nat.le_add_right _ _).trans paid)

theorem unshifted_second (lo : L.endA < P.s 0)
    (miss : P.s 0 + P.bidD q t h r < BidFirst.cost P q t h X a) :
    ∃ b m, Second P q t h X r a 0 r b m := by
  have large : P.s 0 ≤ L.finalA := by
    apply le_of_not_gt
    intro gt
    rw [L.first_cost] at miss
    have small : P.s 0 < L.fset.card*⌈h⌉₊ + L.extras h := by omega
    have hit := L.first_target _ gt (Nat.add_sub_of_le small.le)
    have dep := L.toEvent.bidD_hit.mpr hit
    omega
  obtain ⟨late,frac,m,more,room,eq⟩ := L.second_range lo large
  refine ⟨L.height,m,L.many,by simp,L.first_controls le_rfl,more,room,?_,?_,?_⟩
  · simpa [L.first_cost] using eq
  · rw [target,frac,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith only [late,L.p_eq,L.bidH_offer]
  linarith only [L.p_eq,L.bidH_offer,omega_lt L]

end Selection
end EFX.Board
