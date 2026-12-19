import EFX.Reprice

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

namespace Repriced
variable {T : ι → Slot} (H : P.Repriced q t h X i j r m a w l T)
include H

theorem own (b : ι) :
    value (P.v b) (deal q w l T b) =
      (P.reduced q X a w T (Equiv.swap w l b) + P.funded q t h X a b)*P.v b 0 := by
  by_cases bl : b = l
  · subst b
    rw [deal,Equiv.swap_apply_right,H.special,reduced,if_pos rfl,H.special,Slot.level,
      Slot.load,bareMixed]
    simp only [value_add,value_parcel]
    have e := congrArg (· * P.v l 0) H.mixed_owner
    dsimp only at e
    rw [mul_assoc,P.rho_mul] at e
    linarith only [e]
  by_cases bw : b = w
  · subst b
    have e := H.lower_new bl
    rw [deal,Equiv.swap_apply_left,reduced,if_neg (Ne.symm bl),H.basic _ e.1,
      credit,if_pos e.1,load_base,Slot.level_base,value_parcel,← e.2,mul_assoc,P.rho_mul]
  rw [deal,Equiv.swap_apply_of_ne_of_ne bw bl,(H.rest b bw).bill,reduced,if_neg bw,funded]
  ring

theorem ask (b c : ι) (p : Good) (hp : p = 0 ∨ 0 < (T c).load q p) :
    value (P.v b) ((T c).load q) + P.v b 0 ≤
      (P.reduced q X a w T c + P.funded q t h X a b)*P.v b 0 + P.v b p := by
  by_cases e : c = w
  · subst c
    rw [H.special] at hp ⊢
    refine le_trans (mixed_ceiling (P := P) (q := q) (x := m) H.pos b p hp) (add_le_add ?_ le_rfl)
    apply mul_le_mul_of_nonneg_right _ (P.pos b 0).le
    rw [reduced,if_pos rfl,H.special,Slot.level,bareMixed]
    dsimp
    linarith only [H.mixed b]
  by_cases lo : P.lowerRole X c
  · rw [H.basic c lo,load_base] at hp
    rw [H.basic c lo,load_base]
    refine le_trans (P.payB b H.toEvent.book.depth p hp) (add_le_add ?_ le_rfl)
    apply mul_le_mul_of_nonneg_right _ (P.pos b 0).le
    rw [reduced,if_neg e,credit,if_pos lo,H.basic c lo,Slot.level_base]
    exact H.lower b
  have pay := (H.rest c e).ceiling b p hp
  rw [reduced,if_neg e,credit,if_neg lo,sub_zero]
  exact pay.trans (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add_left (H.paid b) _) (P.pos b 0).le) le_rfl)

theorem prices : Prices P.v (deal q w l T) 0 (P.reduced q X a w T ∘ Equiv.swap w l) := by
  intro b c p hp
  have le := H.ask b (Equiv.swap w l c) p hp
  rw [H.own,Function.comp_apply,Function.comp_apply,deal]
  linarith only [le]

theorem usual (b : ι) (ne : b ≠ l) (nw : b ≠ w) :
    ((q : ℝ) + P.surplus q t h b)*P.v b 0 ≤ value (P.v b) (deal q w l T b) := by
  rw [H.own]
  apply mul_le_mul_of_nonneg_right _ (P.pos b 0).le
  rw [Equiv.swap_apply_of_ne_of_ne nw ne,reduced,if_neg nw,funded]
  linarith only [Slot.level_ge q (T b)]

end Repriced
end EFX.Board
