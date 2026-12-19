import EFX.MenuHigh
import EFX.UnitStrip
import EFX.Later

noncomputable section
namespace EFX.Board
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

namespace Event
variable (E : P.Event q t h X i j r)
include E

/-- The entire closed unit band, when the ordinary G positions have
room for all B copies. No restriction on the supply of A. -/
theorem unit_room (unit : h ≤ (q : ℝ)+1)
    (b : P.s 1 ≤ (q+1)*(P.G \ owners X).card) : Solvable P.v P.s := by
  letI : Nonempty ι := ⟨i⟩
  have H := E.book
  by_cases a : P.s 0 < (q+1)*(P.Gᶜ \ owners X).card
  · exact H.sparse (z := 0) (by simpa using a) (by simpa using b)
  have le := le_of_not_gt a
  rcases b.eq_or_lt with eq|lt
  · exact E.unit_large unit le eq.ge
  obtain ⟨U,S,p,y,F,c⟩ := H.current.priced lt
  apply F.unit_case unit
  rw [c]
  exact (Nat.mul_le_mul_right _ (Nat.le_succ q)).trans le

theorem unit_left (unit : h ≤ (q : ℝ)+1)
    (a : (q+1)*(P.Gᶜ \ owners X).card ≤ P.s 0) : Solvable P.v P.s := by
  rcases le_total (P.s 1) ((q+1)*(P.G \ owners X).card) with b|b
  · exact E.unit_room unit b
  exact E.unit_large unit a b

theorem priced_room
    (b : P.s 1 < (q+1)*(P.G \ owners X).card)
    (budget : q*(P.Gᶜ \ owners X).card +
      ((owners X)ᶜ.card)*⌈h-q⌉₊ ≤ P.s 0) : Solvable P.v P.s := by
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨U,S,p,y,F,c⟩ := E.book.current.priced b
  apply F.high
  rw [c]
  have ss : Sᶜ.card = (owners X)ᶜ.card := by
    have eq : S.card = (owners X).card :=
      F.C.trans (E.copies.symm.trans (c_count X))
    simp [Finset.card_compl,eq]
  have bound : ∑ a, needed q h U S p y a ≤ Sᶜ.card * ⌈h-q⌉₊ := by
    rw [← sum_flag,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    have nn : 0 ≤ Quota.charge U S p y a := by
      unfold Quota.charge
      split
      · split <;> linarith only [F.lb,F.priced.sign]
      · exact le_rfl
    by_cases s : a ∈ S
    · rw [show flag Sᶜ a = 0 by simp [flag,s],zero_mul]
      apply Nat.ceil_le.mpr
      rw [posted,if_pos s,Nat.cast_zero]
      linarith only [nn]
    rw [show flag Sᶜ a = 1 by simp [flag,s],one_mul]
    apply Nat.ceil_le.mpr
    rw [posted,if_neg s,add_zero]
    linarith only [nn,Nat.le_ceil (h-q)]
  rw [ss] at bound
  exact (Nat.add_le_add_left bound _).trans budget

end Event
end EFX.Board
