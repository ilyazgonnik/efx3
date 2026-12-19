import EFX.SecondData
import EFX.Active
import EFX.ActiveEnd

/-! Quantitative alternatives at the second crossing. The funding
certificate includes all C owners and every unshifted G position. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

open Selection
variable (L : Frame P q t h X i j r a l w b m)

include L
namespace Frame

theorem cut : P.bidD q t h (w-1) = b+1 := by
  have lo : b+1 ≤ P.bidD q t h (w-1) := L.toEvent.bidD_ge.mpr L.S.lower.le
  have hi := L.toEvent.bidD_lower (w-1)
  rw [target] at hi
  have e : (P.bidD q t h (w-1) : ℝ) < (b : ℝ)+1+1 := by
    linarith only [hi,L.S.upper,ceilGap L.toEvent]
  exact le_antisymm (Nat.le_of_lt_succ
    (show P.bidD q t h (w-1) < b+1+1 by exact_mod_cast e)) lo

theorem fund {D T : ℕ} (positive : 0 < T) (wide : 2 ≤ D)
    (sel : Selected P q t h X a b d z) (depth : b < z)
    (left : z+m+P.s 2 < w)
    (fail : T*D + P.bidD q t h (w-T) < b+1+m+(P.Gᶜ ∩ owners X).card) :
    T*D ≤ m + (P.Gᶜ ∩ owners X).card ∧ z < w-T := by
  have hC : (P.Gᶜ ∩ owners X).card ≤ P.s 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq
      ((c_count X).symm.trans L.toEvent.copies)
  have tw := Nat.mul_le_mul_left T wide
  rw [Nat.mul_two] at tw
  have twlt : T < w := by omega
  have cap := L.toEvent.bidD_inc (show w-T ≤ w-1 by omega)
  rw [L.cut] at cap
  have zlt : z < w-T := by omega
  have hit : b ≤ P.bidD q t h z := by
    apply L.toEvent.bidD_ge.mpr
    have hit : reaches P q t h b z :=
      ⟨d,sel.donor,by simpa [netF q t h X a sel.donor] using sel.meets⟩
    rw [target]
    linarith only [L.toEvent.bidH_reaches.mp hit,Nat.le_ceil h]
  have := hit.trans (L.toEvent.bidD_mono zlt.le)
  exact ⟨by omega,zlt⟩

theorem small_bounds (high : (q : ℝ)+1 ≤ h+a)
    (reg : ∀ u ∈ P.G, P.shift q (h+a) u ≠ 0) (ne : ∀ u ∈ P.G, P.R u ≠ t+a)
    (small : w ≤ P.G.card) (left : b+1+m+P.s 2 < w)
    (no : ¬ Solvable P.v P.s) :
    h ≤ q+t ∧ (2 ≤ ⌈h+a-q⌉₊ →
      w < b+1+m+(P.G ∩ owners X).card+(uppers X).card) := by
  obtain ⟨_,_,_,_,A⟩ := L.toEvent.active_account L.first_support high reg ne w small
  have over := lt_of_not_ge (fun h => no (A.solvable L.toEvent L.first_support L.S.stock h))
  have pay := L.S.pay
  constructor
  · apply le_of_not_gt
    intro cheap
    have := A.strong cheap
    have hC : (P.G ∩ owners X).card ≤ P.s 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq
        ((c_count X).symm.trans L.toEvent.copies)
    omega
  intro wide
  have := A.broad wide
  omega

end Frame
end EFX.Board.BidFirst.Shifted
