import EFX.SecondReadyShort

noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w z m k l s n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {L : Frame P q t h X i j r a l w b m}
variable {U : Finset ι}
variable {Y : Allocation ι}
namespace Launch
variable (H : Launch L d z s U) (Q : State P H.D k n Y)
include H


include Q

theorem stop (small : ∀ p A, active h b z p A → A 2 = 0 ∧ tiny P q t h d A)
    (left : Stop P H.D k n Y)
    (room : (P.G \ H.T).card ≤ s + (P.Gᶜ ∩ owners X).card ∨
      H.D.fuel ≤ H.T.card + (P.Gᶜ ∩ owners X).card)
    (A : supply Y 0 + l*P.Gᶜ.card = P.s 0)
    (B : supply Y 1 + (H.D.fuel-n) + l*P.G.card = P.s 1)
    (C : supply Y 2 = P.s 2) : Solvable P.v P.s := by
  by_cases eq : n = H.D.fuel
  · exact BidFirst.Shifted.close A (by simpa [eq] using B) C Q.safe
  have lt : n < H.D.fuel := by have := Q.cap; omega
  obtain ⟨tiny,pay⟩ := left.resolve_left eq
  by_cases cap : H.D.fuel-n ≤ H.T.card + (titles P Y).card
  · exact H.short_finish Q lt pay cap A B C
  have sz := H.title_count Q C
  have num : (P.G \ H.T).card ≤ s + (P.Gᶜ ∩ owners X).card := by omega
  refine finish H.rules Q (q := q) (t := t) (h := h) (d := d) (T := H.T) ?_ pay
    (lt_of_not_ge cap) (by omega)
  refine ⟨H.proper,rfl,L.floor_ge,fun _ _ => le_rfl,rfl,?_,?_,?_,fun p _ A => small p A,
    H.cover (lt_of_le_of_lt (show k*P.G.card ≤ n from Q.spent) lt) (Finset.Subset.refl _)
      (Or.inr H.reserve),A,B,C⟩
  · change _ ≤ P.Gᶜ.card*(P.Gᶜ.card+1) + s + 1 + (P.Gᶜ ∩ owners X).card
    omega
  · intro u f high
    rw [base,surplus,P.outside f]
    simp only [sub_self,mul_zero,mul_one]
    rw [max_eq_left (show (q:ℝ)+1-(q+t) ≤ 0 by linarith only [L.toEvent.premium]),
      max_eq_left (sub_nonneg.mpr high)]
    linarith only [L.floor]
  intro u f low
  rw [surplus,P.outside f]
  simp only [sub_self,mul_zero,mul_one]
  rw [max_eq_left (show (q:ℝ)+1-(q+t) ≤ 0 by linarith only [L.toEvent.premium]),
    max_eq_right (sub_nonpos.mpr low.le)]

end Launch
end EFX.Board.Selection.Last