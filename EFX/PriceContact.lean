import EFX.Deploy

noncomputable section
namespace EFX.Board
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

variable {x : ι → ℕ} {n : ℕ} {l : ι} {π : Equiv.Perm ι}

namespace Move
variable (M : P.Move q t h X l π)
include M

theorem dual (H : P.Book q t h X r) (D : P.Run q t h X n x)
    (A : P.Award q t h X i l 1) :
    Prices P.raised (P.deploy q X x l π) 0 (P.fee q t h X x l π) := by
  apply prices_of_support _ _ P.minimum
  intro a b
  rw [M.exact H D A,P.a_val]
  by_cases e : b = l
  · subst b
    rw [M.item D,value_add,value_single,value_single,P.b_val,P.c_val,
      show P.fee q t h X x l π l = h + P.offer q t h 1 l by simp [fee]]
    have bid : t < P.offer q t h 1 l := by simpa using A.bid
    have hi := A.maximal a
    change P.K a + (1 : ℕ) * P.R a - h - P.surplus q t h a ≤ P.offer q t h 1 l at hi
    rw [Nat.cast_one,one_mul] at hi
    have le : max 1 (P.K a) + P.R a ≤ h + P.offer q t h 1 l + P.surplus q t h a := by
      rcases le_total (P.K a) 1 with d|d
      · rw [max_eq_left d]
        linarith only [H.protect a,bid,P.unit,H.floor,H.premium]
      rw [max_eq_right d]
      linarith only [hi]
    have e := mul_le_mul_of_nonneg_right le (P.pos a 0).le
    rw [add_mul,max_mul_of_nonneg _ _ (P.pos a 0).le,one_mul,P.Kc,P.Rc] at e
    linarith only [e]
  rw [deploy,give,if_neg e,Function.comp_apply,
    show P.fee q t h X x l π b = bill q t h X x (π b) from if_neg e]
  linarith only [H.charge x a (π b)]

theorem increase (H : P.Book q t h X r) (D : P.Run q t h X n x)
    (A : P.Award q t h X i l 1) (sat : ∀ a, h ≤ bill q t h X x a) (a : ι) :
    value (P.raised a) (P.loaded q X x a) ≤ value (P.raised a) (P.deploy q X x l π a) := by
  rw [M.exact H D A,H.exact_value]
  apply mul_le_mul_of_nonneg_right _ (P.pos a 0).le
  apply add_le_add_right
  rw [fee]
  by_cases e : a = l
  · subst a
    rw [if_pos rfl]
    have bid : t < P.offer q t h 1 l := by simpa using A.bid
    by_cases p : 0 < x l
    · linarith only [(D.last l p).1,bid,H.premium]
    have low : tag q t h X l ≤ h + t := by
      unfold tag Sweep.price
      split
      · linarith only [H.premium]
      split <;> linarith only [H.premium,H.base_le]
    rw [bill,Nat.eq_zero_of_not_pos p,Nat.cast_zero,add_zero]
    linarith only [bid,low]
  rw [if_neg e]
  rcases M.other a e with f|⟨c,_,_⟩
  · rw [f]
  have old : bill q t h X x a = h := by simp [bill,tag,Sweep.price,c,D.bare a c]
  rw [old]
  exact sat _

theorem fair (H : P.Book q t h X r) (D : P.Run q t h X n x)
    (A : P.Award q t h X i l 1) (sat : ∀ a, h ≤ bill q t h X x a) :
    Fair P.raised (P.deploy q X x l π) := by
  intro a b p hp
  apply le_trans _ (M.increase H D A sat a)
  by_cases e : b = l
  · subst b
    rw [M.item D] at hp ⊢
    have lim : (h + P.surplus q t h a)*P.v a 0 ≤ value (P.raised a) (P.loaded q X x a) := by
      rw [H.exact_value]
      exact mul_le_mul_of_nonneg_right (add_le_add_right (sat a) _) (P.pos a 0).le
    have title := (H.rightC a).trans lim
    have b : P.raised a 1 ≤ value (P.raised a) (P.loaded q X x a) := by
      rw [P.b_val,← P.Rc]
      apply le_trans _ lim
      apply mul_le_mul_of_nonneg_right _ (P.pos a 0).le
      linarith only [H.protect a,P.unit,H.floor]
    have del := value_erase (P.raised a) _ p hp
    rw [value_add,value_single,value_single] at del
    rcases H.hit.n.cover p with rfl|rfl|rfl
    · simp [single] at hp
    · linarith only [del,title]
    · linarith only [del,b]
  rw [deploy,give,if_neg e,Function.comp_apply] at hp ⊢
  exact D.fair a (π b) p hp

theorem close [Nonempty ι] (H : P.Book q t h X 1) (D : P.Run q t h X n x)
    (A : P.Award q t h X i l 1) (sat : ∀ a, h ≤ bill q t h X x a)
    (small : q*(P.Gᶜ \ owners X).card + n ≤ P.s 0) : Solvable P.v P.s := by
  let m := P.s 0 - (q*(P.Gᶜ \ owners X).card + n)
  obtain ⟨Y,_,hy,hf,_,fixed⟩ := (M.dual H D A).fill P.raised_nonneg (M.fair H D A sat) m
  have e : P.accurate Y := by
    intro a p hp
    by_cases h : p = 0
    · rw [h,P.a_val]
    rw [fixed a p h] at hp
    exact M.accurate H D A a p hp
  refine ⟨Y,?_,e.transfer hf⟩
  unfold Complete
  rw [hy,deploy_total]
  obtain ⟨a,b,c⟩ := H.supplies D
  funext p
  rcases H.hit.n.cover p with rfl|rfl|rfl
  · simpa [parcel,single,a,m] using Nat.add_sub_of_le small
  · simpa [parcel,single] using b
  · simpa [parcel,single] using c

end Move
end EFX.Board
