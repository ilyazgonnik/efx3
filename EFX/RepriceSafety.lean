import EFX.RepriceDual

/-! At the discount event a new lower owner need not attain q plus
the old surplus. We prove two separate bounds. Ordinary deletions
are covered by q favorite copies. The mixed target is covered by the
discounted floor q−a plus the new surplus. -/
noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

namespace Repriced
variable {T : ι → Slot} (H : P.Repriced q t h X i j r m a w l T)
include H

theorem favorite_floor (b : ι) :
    (q : ℝ)*big P.v 0 1 b ≤ value (P.v b) (deal q w l T b) := by
  by_cases bl : b = l
  · subst b
    have le : (q : ℝ)*P.rho l ≤ r*P.rho l + (⌈(q : ℝ)-m⌉₊ : ℝ) := by
      linarith only [H.protection,Nat.le_ceil ((q : ℝ)-m)]
    have z := mul_le_mul_of_nonneg_right le (P.pos l 0).le
    rw [mul_assoc,add_mul,mul_assoc,P.rho_mul] at z
    rw [deal,Equiv.swap_apply_right,H.special,bareMixed,Slot.load]
    simpa only [value_add,value_parcel,big,max_eq_right (P.group l H.side)] using z
  by_cases bw : b = w
  · subst b
    rw [deal,Equiv.swap_apply_left,H.basic _ (H.lower_new bl).1,load_base,
      value_parcel,big,max_eq_right (P.group w H.group)]
  apply le_trans _ (H.usual b bl bw)
  rw [← P.Rc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (P.pos b 0).le
  linarith only [P.surplusB q t h b]

theorem true_floor (b : ι) : ((q : ℝ)-a + P.funded q t h X a b)*P.v b 0 ≤
    value (P.v b) (deal q w l T b) := by
  rw [H.own]
  apply mul_le_mul_of_nonneg_right _ (P.pos b 0).le
  apply add_le_add_right
  have general (c : ι) : (q : ℝ)-a ≤ P.reduced q X a w T c := by
    apply sub_le_sub (Slot.level_ge _ _)
    unfold credit
    split
    · exact le_rfl
    split
    · exact le_rfl
    exact H.nonneg
  exact general _

theorem mixed_deletion (b : ι) (p : Good) (hp : 0 < (T w).load q p) :
    value (P.v b) (erase ((T w).load q) p) ≤ value (P.v b) (deal q w l T b) := by
  have le : m ≤ (q : ℝ) :=
    H.mass.trans (by exact_mod_cast H.bound)
  have charge : P.reduced q X a w T w < (q : ℝ)-a+1 := by
    rw [reduced,if_pos rfl,H.special,bareMixed,Slot.level]
    dsimp only
    linarith only [Nat.ceil_lt_add_one (sub_nonneg.mpr le)]
  have bound := mul_le_mul_of_nonneg_right charge.le (P.pos b 0).le
  have t := H.ask b w p (Or.inr hp)
  have u := value_erase (P.v b) _ _ hp
  linarith only [bound,t,u,H.true_floor b]

theorem fair : Fair P.v (deal q w l T) := by
  intro b c p hp
  change 0 < (T (Equiv.swap w l c)).load q p at hp
  rw [deal]
  by_cases e : Equiv.swap w l c = w
  · rw [e] at hp ⊢
    exact H.mixed_deletion b p hp
  exact ((H.rest _ e).paid (H.forms _ e) b p hp).trans (H.favorite_floor b)

theorem enough (budget : P.threshold q X m ≤ P.s 0) : Solvable P.v P.s := by
  letI : Nonempty ι := ⟨i⟩
  let n := P.s 0 - P.threshold q X m
  obtain ⟨Y,_,hy,fair,_⟩ := H.prices.fill (positive_nonnegative P.pos) H.fair n
  refine ⟨Y,?_,fair⟩
  unfold Complete
  rw [hy,deal_stock]
  funext p
  rcases H.toEvent.book.hit.n.cover p with rfl|rfl|rfl
  · simp only [Pi.add_apply,H.A,parcel]
    exact Nat.add_sub_of_le budget
  · simp [H.B,parcel]
  · simp [H.C,parcel]

end Repriced

theorem Event.enter (E : P.Event q t h X i j r) (many : 2 ≤ r)
    (peak : P.Peak q t h r m) (paid : P.threshold q X m ≤ P.s 0) :
    Solvable P.v P.s ∨ ∃ a d, P.Ladder q t h X i j r a (m-a) d := by
  rcases E.path many peak with ⟨a,w,l,H⟩|A
  · obtain ⟨T,R⟩ := H.plan
    exact Or.inl (R.enough paid)
  exact Or.inr A

end EFX.Board
