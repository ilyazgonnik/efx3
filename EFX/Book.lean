import EFX.Event
import EFX.SurplusCap

/-! Books of optimal roles before the jump, with the B deficit listed separately. -/
noncomputable section
namespace EFX.Board
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)

def beforeStock (q : ℕ) (X : ι → Jump.Pick) : Bundle :=
  fun x => if x = 1 then Jump.B P.G q X else P.s x

structure Book (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (r : ℕ) : Prop where
  layer : q ≤ P.d
  premium : 1 ≤ t
  floor : (P.d : ℝ) ≤ h
  choice : ∀ l, P.allowed q t h l (X l)
  copies : Jump.C X = P.s 2
  stock : P.s 1 = Jump.B P.G q X + r
  depth : 1 ≤ q
  openF : (P.Gᶜ \ owners X).Nonempty

variable {P} {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

theorem Event.book (H : P.Event q t h X i j r) : P.Book q t h X r := by
  refine ⟨H.layer,H.premium,H.floor,H.choice,H.copies,?_,H.pos.trans_le H.bound,?_⟩
  · rw [b_count H.choice]; exact H.stock
  · exact ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr H.outside,by simp [H.ordinary]⟩⟩

namespace Book
variable (H : P.Book q t h X r)
include H

theorem hit : Hit P.v (P.beforeStock q X) 0 1 2 P.G (owners X) (uppers X) q t h := by
  let D : Board ι := { P with s := P.beforeStock q X }
  exact support (P := D) H.layer H.floor H.choice H.copies rfl

theorem cost : P.s 1 = q * (P.G \ owners X).card + (uppers X).card + r := by
  rw [H.stock,b_count H.choice]

theorem sparse {z : ℕ} (a : P.s 0 + z * (P.Gᶜ \ owners X).card <
      (q+1)*(P.Gᶜ \ owners X).card)
    (b : P.s 1 ≤ (q+1)*(P.G \ owners X).card + z) : Solvable P.v P.s := by
  have c := (c_count X).symm.trans H.copies
  exact surplus_groups H.hit.n P.pos P.group P.other c
    (c.trans_lt P.small) H.hit.winners a b

theorem cheap (a : P.s 0 + r * (P.Gᶜ \ owners X).card <
      (q+1)*(P.Gᶜ \ owners X).card) : Solvable P.v P.s := by
  apply H.sparse a
  rw [H.cost,Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Finset.card_le_card H.hit.extra) _) _

theorem first_low (hr : r = 1) (a : P.s 0 < q*(P.Gᶜ \ owners X).card) :
    Solvable P.v P.s := by
  apply H.cheap
  rw [hr,one_mul,Nat.succ_mul]
  omega

end Book
end EFX.Board
