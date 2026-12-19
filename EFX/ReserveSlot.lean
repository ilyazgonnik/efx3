import EFX.TargetPrice
import EFX.Award

/-!
A position is evaluated at the original preferences. Its quote includes
the cost of deleting a B if it is cheaper than A for the observer.
This allows a mixed role to compete against ordinary roles.
-/
noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

def rho (P : Board ι) (l : ι) := P.v l 1 / P.v l 0
def mixedBid (P : Board ι) (q : ℕ) (t h : ℝ) (z : ℕ) (a : ι) :=
  ((z : ℝ)-1)*P.rho a + P.R a - P.surplus q t h a

omit [DecidableEq ι] in
theorem rho_mul (P : Board ι) (i : ι) : P.rho i * P.v i 0 = P.v i 1 :=
  div_mul_cancel₀ _ (P.pos i 0).ne'
omit [DecidableEq ι] in
theorem rho_in (P : Board ι) (m : i ∈ P.G) : P.rho i = P.R i := by
  rw [R,big,max_eq_right (P.group i m)]
  rfl
omit [DecidableEq ι] in
theorem rho_pos (P : Board ι) (i : ι) : 0 < P.rho i :=
  div_pos (P.pos i 1) (P.pos i 0)
omit [DecidableEq ι] in
theorem rho_le (P : Board ι) (i : ι) : P.rho i ≤ P.R i :=
  div_le_div_of_nonneg_right (le_max_right _ _) (P.pos i 0).le

structure Slot where
  goods : Bundle
  cost : ℝ

def Slot.load (q : ℕ) (w : Slot) := w.goods + parcel ⌈(q : ℝ)-w.cost⌉₊ 0
def standard (P : Board ι) (q : ℕ) (t h : ℝ) (l : ι) : Jump.Pick → Slot
  | none => ⟨single 2,h⟩
  | some b => if l ∈ P.G then
      (if b then ⟨parcel (q+1) 1,(q : ℝ)+t⟩ else ⟨parcel q 1,q⟩) else ⟨0,0⟩

structure Supported (P : Board ι) (q : ℕ) (t h : ℝ) (i : ι) (w : Slot) : Prop where
  own : value (P.v i) w.goods = (w.cost + P.surplus q t h i)*P.v i 0
  ask : ∀ a p, p = 0 ∨ 0 < w.goods p →
    value (P.v a) w.goods + P.v a 0 ≤ (w.cost + P.surplus q t h a)*P.v a 0 + P.v a p
  base : ∀ a p, 0 < w.goods p →
    value (P.v a) (erase w.goods p) ≤ (q : ℝ)*big P.v 0 1 a

section
omit [DecidableEq ι]

theorem payB (P : Board ι) (a : ι) {z : ℕ} (_pos : 0 < z) (p : Good)
    (hp : p = 0 ∨ 0 < parcel z 1 p) :
    value (P.v a) (parcel z 1) + P.v a 0 ≤
      (((z : ℝ)-1)*P.rho a + P.R a)*P.v a 0 + P.v a p := by
  rw [value_parcel,add_mul,mul_assoc,P.rho_mul,P.Rc]
  rcases hp with e|u
  · rw [e]; linarith only [show P.v a 1 ≤ big P.v 0 1 a from le_max_right _ _]
  have e : p = 1 := by by_contra ne; simp [parcel,Ne.symm ne] at u
  rw [e]; linarith only [show P.v a 0 ≤ big P.v 0 1 a from le_max_left _ _]

theorem deleteB (P : Board ι) (a : ι) {z : ℕ} (le : z ≤ q+1) (p : Good)
    (hp : 0 < parcel z 1 p) :
    value (P.v a) (erase (parcel z 1) p) ≤ (q : ℝ)*big P.v 0 1 a := by
  have eq : p = 1 := by by_contra ne; simp [parcel,Ne.symm ne] at hp
  have hd := value_erase (P.v a) _ _ hp
  rw [value_parcel] at hd
  have b := mul_le_mul_of_nonneg_right (show (z : ℝ) ≤ (q : ℝ)+1 by exact_mod_cast le)
    (P.pos a 1).le
  rw [eq] at hd ⊢
  linarith only [hd,b,mul_le_mul_of_nonneg_left
    (show P.v a 1 ≤ big P.v 0 1 a from le_max_right _ _) (Nat.cast_nonneg q (α := ℝ))]

theorem standardB {z : ℕ} {b : ℝ} (sub : i ∈ P.G) (pos : 0 < z) (le : z ≤ q+1)
    (own : (z : ℝ)*P.R i = b + P.surplus q t h i)
    (bound : ∀ a, (z : ℝ)*P.R a ≤ b + P.surplus q t h a) :
    P.Supported q t h i ⟨parcel z 1,b⟩ := by
  refine ⟨?_,?_,fun a p => P.deleteB a le p⟩
  · simp only [value_parcel,← own,mul_assoc,P.Rc,big,max_eq_right (P.group i sub)]
  intro a p hp
  refine le_trans (P.payB a pos p hp) (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_right _ (P.pos a 0).le
  have one : (1 : ℝ) ≤ z := by exact_mod_cast pos
  linarith only [bound a,mul_le_mul_of_nonneg_left (P.rho_le a) (sub_nonneg.mpr one)]

theorem mixedSlot {z : ℕ} (pos : 0 < z) (le : z ≤ q) (g : i ∈ P.G)
    (best : ∀ a, P.mixedBid q t h z a ≤ P.mixedBid q t h z i) :
    P.Supported q t h i ⟨parcel z 1,P.mixedBid q t h z i⟩ := by
  refine ⟨?_,?_,fun a p => P.deleteB a (le.trans (Nat.le_succ _)) p⟩
  · dsimp only
    rw [value_parcel,mixedBid,P.rho_in g,sub_add_cancel,
      show ((z : ℝ)-1)*P.R i + P.R i = z*P.R i by ring,mul_assoc,P.Rc,
      big,max_eq_right (P.group i g)]
  intro a p hp
  refine le_trans (P.payB a pos p hp) (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_right _ (P.pos a 0).le
  exact sub_le_iff_le_add.mp (best a)

end

theorem Book.standard_ok (H : P.Book q t h X r) {w : Jump.Pick}
    (a : P.allowed q t h i w) : P.Supported q t h i (P.standard q t h i w) := by
  cases w with
  | none =>
    rw [standard]
    refine ⟨?_,?_,?_⟩
    · dsimp only
      rw [value_single,title_eq a,add_comm h,sub_add_cancel,P.Kc]
    · intro b p hp
      simp only [value_single]
      rcases hp with e|e
      · rw [e]
        exact add_le_add (by rw [← P.Kc b]
                             exact mul_le_mul_of_nonneg_right
                               (by linarith only [P.surplusC q t h b]) (P.pos b 0).le) le_rfl
      have eq : p = 2 := by by_contra ne; simp [single,Ne.symm ne] at e
      have m : 1 ≤ h + P.surplus q t h b :=
        le_add_of_le_of_nonneg (P.unit.trans H.floor) (P.surplus_nn q t h b)
      rw [eq,add_comm]
      exact add_le_add (le_mul_of_one_le_left (P.pos b 0).le m) le_rfl
    · intro b p hp
      have eq : p = 2 := by by_contra ne; simp [single,Ne.symm ne] at hp
      dsimp only
      rw [eq,show erase (single 2) 2 = 0 by funext k; simp [erase],value_zero]
      exact mul_nonneg (Nat.cast_nonneg _) ((P.pos b 0).le.trans (le_max_left _ _))
  | some u =>
    cases u
    · rw [standard]
      by_cases g : i ∈ P.G
      · rw [if_pos g,if_neg (by decide : false ≠ true)]
        refine standardB g H.depth (Nat.le_succ _) ?_ (fun b => ?_)
        · rw [lower_eq a]; ring
        · linarith only [P.surplusB q t h b]
      rw [if_neg g]
      refine ⟨by simp [lower_eq a,P.outside g],?_,by simp⟩
      intro b p hp
      have e : p = 0 := hp.resolve_right (by simp)
      rw [e]
      simp only [value_zero,zero_add]
      exact le_add_of_nonneg_left (mul_nonneg (P.surplus_nn q t h b) (P.pos b 0).le)
    · have g : i ∈ P.G := a.2.2
      rw [standard,if_pos g,if_pos rfl]
      refine standardB g (Nat.succ_pos _) le_rfl ?_ (fun b => ?_)
      · rw [upper_eq a,Nat.cast_add,Nat.cast_one]; ring
      · rw [Nat.cast_add,Nat.cast_one]; linarith only [P.surplusU q t h b]

end EFX.Board
