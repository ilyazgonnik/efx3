import EFX.BookPrice

/-! Fill A up to the first contact with the C price. At equal prices an
ordinary F position goes first. The previous charge of every occupied
A position is recorded against the current charges of all agents. -/
noncomputable section
namespace EFX.Board
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

def bill (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (x : ι → ℕ) (a : ι) :=
  tag q t h X a + x a

def loaded (P : Board ι) (q : ℕ) (X : ι → Jump.Pick) (x : ι → ℕ) :=
  padded (P.cargo q X) 0 x

structure Run (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (n : ℕ) (x : ι → ℕ) : Prop where
  amount : supply (P.loaded q X x) = supply (P.cargo q X) + parcel n 0
  fair : Fair P.raised (P.loaded q X x)
  last : ∀ a, 0 < x a → bill q t h X x a - 1 < h ∧
    ∀ b, bill q t h X x a - 1 ≤ bill q t h X x b ∧
      (b ∉ P.G → a ∈ P.G → bill q t h X x a - 1 < bill q t h X x b)

variable {x : ι → ℕ} {n : ℕ}

namespace Book
variable (H : P.Book q t h X r)
include H

theorem exact_value (x : ι → ℕ) (a : ι) :
    value (P.raised a) (P.loaded q X x a) =
      (bill q t h X x a + P.surplus q t h a) * P.v a 0 := by
  rw [loaded,padded,value_add,value_parcel,P.a_val,H.own_price,bill]; ring

theorem charge (x : ι → ℕ) (a b : ι) :
    value (P.raised a) (P.loaded q X x b) ≤
      (bill q t h X x b + P.surplus q t h a) * P.v a 0 := by
  rw [loaded,padded,value_add,value_parcel,P.a_val,bill]
  linarith only [H.bound_price a b]

theorem start_run : P.Run q t h X 0 0 := by
  have eq : P.loaded q X 0 = P.cargo q X := by funext a; simp [loaded,padded]
  exact ⟨by rw [eq,parcel_zero,add_zero],by rw [eq]; exact H.hit.fair,by simp⟩

theorem advance [Nonempty ι] (D : P.Run q t h X n x)
    (low : ¬ ∀ a, h ≤ bill q t h X x a) : ∃ y, P.Run q t h X (n+1) y := by
  let w : ι → ℕ := fun a => if a ∈ P.G then 1 else 0
  obtain ⟨k,first⟩ := lex_min (bill q t h X x) w
  have least (a : ι) : bill q t h X x k ≤ bill q t h X x a :=
    le_of_not_gt (fun e => first a (Or.inl e))
  have under : bill q t h X x k < h := by
    by_contra! e
    exact low (fun a => e.trans (least a))
  have src (a : ι) : value (P.raised a) (P.loaded q X x k) ≤
      value (P.raised a) (P.loaded q X x a) := by
    rw [H.exact_value]
    exact (H.charge x a k).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right (least a) _) (P.pos a 0).le)
  let y := fun a => if a = k then x a + 1 else x a
  have eq : P.loaded q X y = give (P.loaded q X x) 0 k := by
    funext a
    by_cases e : a = k <;> simp [loaded,padded,give,y,e,parcel_succ,add_assoc]
  have mono (a : ι) : bill q t h X x a ≤ bill q t h X y a := by
    unfold bill
    have : x a ≤ y a := by unfold y; split <;> omega
    exact add_le_add_left (Nat.cast_le.mpr this) _
  refine ⟨y,?_,?_,?_⟩
  · rw [eq,supply_give,D.amount,parcel_succ,add_assoc]
  · rw [eq]; exact append_source P.minimum P.raised_nonneg D.fair k src
  · intro a ha
    by_cases e : a = k
    · subst a
      rw [show bill q t h X y k - 1 = bill q t h X x k by simp [bill,y]; ring]
      refine ⟨under,fun b => ⟨(least b).trans (mono b),?_⟩⟩
      intro f g
      have lt : w b < w k := by simp [w,f,g]
      exact lt_of_lt_of_le (lt_of_not_ge (fun le => first b (before_of_le le lt))) (mono b)
    · have ee : y a = x a := if_neg e
      rw [ee] at ha
      have old := D.last a ha
      rw [show bill q t h X y a = bill q t h X x a by rw [bill,ee,bill]]
      exact ⟨old.1,fun b => ⟨(old.2 b).1.trans (mono b),fun f g =>
        ((old.2 b).2 f g).trans_le (mono b)⟩⟩

theorem stop [Nonempty ι] (m : ℕ) :
    (∃ n x, n ≤ m ∧ P.Run q t h X n x ∧ ∀ a, h ≤ bill q t h X x a) ∨
      ∃ x, P.Run q t h X (m+1) x := by
  have prev : ∀ k : ℕ, (∃ n x, n < k ∧ P.Run q t h X n x ∧
      ∀ a, h ≤ bill q t h X x a) ∨ ∃ x, P.Run q t h X k x := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨_,H.start_run⟩
    | succ k ih =>
      rcases ih with ⟨n,x,lt,d,e⟩ | ⟨x,d⟩
      · exact Or.inl ⟨n,x,by omega,d,e⟩
      by_cases e : ∀ a, h ≤ bill q t h X x a
      · exact Or.inl ⟨k,x,by omega,d,e⟩
      exact Or.inr (H.advance d e)
  simpa only [Nat.lt_succ_iff] using prev (m+1)

end Book

namespace Run
variable (D : P.Run q t h X n x)
include D
theorem bare (a : ι) (c : X a = none) : x a = 0 := by
  by_contra! z
  have e := (D.last a (Nat.pos_of_ne_zero z)).1
  have le : (1 : ℝ) ≤ x a := by exact_mod_cast (Nat.pos_of_ne_zero z : 1 ≤ x a)
  simp [bill,tag,Sweep.price,c] at e
  linarith
theorem original (a : ι) (c : X a = none) : P.loaded q X x a = single 2 := by
  simp [loaded,padded,D.bare a c,cargo,lot,c]
end Run
end EFX.Board
