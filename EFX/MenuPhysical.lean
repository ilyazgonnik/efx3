import EFX.MenuSupport
import EFX.BookStock
import EFX.FinishCut

/-! Physical layers for a price menu. V receives the B bonuses. D is
the set of ordinary agents receiving one extra A. -/
noncomputable section
namespace EFX.Board
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {h p y : ℝ} {U S V D : Finset ι}

def batch (P : Board ι) (V S D : Finset ι) :=
  padded (P.seed V S) 0 (flag D)

theorem batch_value (P : Board ι) (V S D : Finset ι) (i j : ι) :
    value (P.raised i) (P.batch V S D j) =
      value (P.raised i) (P.seed V S j) + (flag D j : ℝ)*P.v i 0 := by
  rw [batch,padded,value_add,value_parcel,P.a_val]

theorem batch_stock (P : Board ι) (V S D : Finset ι) :
    supply (P.batch V S D) 0 = P.d * (P.Gᶜ \ S).card + D.card ∧
    supply (P.batch V S D) 1 = P.d * (P.G \ S).card + V.card ∧
    supply (P.batch V S D) 2 = S.card := by
  have e : supply (P.batch V S D) = supply (P.seed V S) + parcel D.card 0 := by
    funext p
    by_cases hp : (0 : Good) = p <;>
      simp [batch,supply,padded,parcel,hp,Finset.sum_add_distrib,sum_flag]
  rw [e]
  simp [P.supply_a,P.supply_b,P.supply_c,parcel]

namespace Menu
variable (H : P.Menu P.d h U S p y)
include H

theorem precise (sub : V ⊆ P.G) (D : Finset ι) : P.accurate (P.batch V S D) := by
  intro i a m
  have cover : ∀ a : Good, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases cover a with rfl | rfl | rfl
  · exact P.a_val i
  · have g : i ∈ P.G := by
      by_contra out
      have v : i ∉ V := fun a => out (sub a)
      simp [batch,padded,P.seed_b,flag,out,v,parcel] at m
    rw [P.b_val,big,max_eq_right (P.group _ g)]
  · have c : i ∈ S := by by_contra out; simp [batch,padded,P.seed_c,flag,out,parcel] at m
    rw [P.c_val,max_eq_right (H.strong c)]

theorem win (i : ι) (c : i ∈ S) :
    (P.d : ℝ)*big P.v 0 1 i ≤ P.raised i 2 := by
  have a := mul_le_mul_of_nonneg_right (H.pays c) (P.pos i 0).le
  rw [mul_assoc,P.Rc,P.Kc] at a
  exact a.trans (by rw [P.c_val]; exact le_max_right _ _)

theorem floor (V D : Finset ι) (i : ι) :
    (P.d : ℝ)*big P.v 0 1 i ≤ value (P.raised i) (P.batch V S D i) := by
  rw [P.batch_value,seed,value_add]
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_
    (value_nonneg (P.raised_nonneg i) _)) (mul_nonneg (Nat.cast_nonneg _) (P.pos i 0).le)
  by_cases c : i ∈ S
  · rw [if_pos c,value_single]; exact H.win i c
  rw [if_neg c,value_parcel]
  by_cases g : i ∈ P.G
  · rw [if_pos g,P.b_val]
  rw [if_neg g,P.a_val,big,max_eq_left (P.other _ g)]

theorem fair (sub : V ⊆ P.G) (sep : Disjoint D S) (dis : Disjoint D V)
    (safe : Disjoint V S ∨ ∀ a, P.raised a 2 ≤ value (P.raised a) (P.batch V S D a)) :
    Fair P.raised (P.batch V S D) := by
  apply (fair_iff _ _).mpr
  intro i j a ha
  have b : 0 ≤ big P.v 0 1 i := (P.pos i 0).le.trans (le_max_left _ _)
  have pay := H.floor V D i
  have one : big P.v 0 1 i ≤ value (P.raised i) (P.batch V S D i) :=
    (le_mul_of_one_le_left b P.unit).trans pay
  by_cases c : j ∈ S
  · have nd : j ∉ D := fun d => Finset.disjoint_left.mp sep d c
    by_cases v : j ∈ V
    · have h := safe.resolve_left (fun e => Finset.disjoint_left.mp e v c) i
      simp [batch,padded,seed,flag,nd,c,v,single,parcel] at ha
      rw [P.batch_value,seed,if_pos c,value_add,value_single,value_parcel,P.b_val,
        show flag D j = 0 from if_neg nd,show flag V j = 1 from if_pos v]
      have cases : a = 2 ∨ a = 1 := by
        by_contra! bad
        simp [Ne.symm bad.1,Ne.symm bad.2] at ha
      rcases cases with rfl|rfl
      all_goals simp only [Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,add_zero]
      all_goals first | linarith only [one] | rw [P.b_val]; linarith only [h]
    · have e : P.batch V S D j = single 2 := by simp [batch,padded,seed,flag,nd,c,v]
      rw [e] at ha ⊢
      have eq : a = 2 := by by_contra ne; simp [single,Ne.symm ne] at ha
      rw [eq,value_single]
      exact le_add_of_nonneg_left (value_nonneg (P.raised_nonneg i) _)
  have base : value (P.raised i) (parcel P.d (if j ∈ P.G then 1 else 0)) ≤
      value (P.raised i) (P.batch V S D i) := by
    rw [value_parcel]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) pay
    split
    · exact (P.b_val i).le
    · rw [P.a_val]; exact le_max_left _ _
  rw [P.batch_value,seed,if_neg c,value_add,value_parcel _ (flag V j)]
  by_cases v : j ∈ V
  · have nd : j ∉ D := fun d => Finset.disjoint_left.mp dis d v
    have g := sub v
    have eq : a = 1 := by
      by_contra ne
      simp [batch,padded,seed,c,g,flag,v,nd,parcel,Ne.symm ne] at ha
    rw [eq]
    simpa [flag,v,nd] using add_le_add base (le_refl (P.raised i 1))
  have amt : (flag D j : ℝ)*P.v i 0 ≤ P.raised i a := by
    apply le_trans _ (P.minimum i a)
    rw [P.a_val]
    exact mul_le_of_le_one_left (P.pos i 0).le (by exact_mod_cast flag_le D j)
  simpa [flag,v] using add_le_add base amt

end Menu
end EFX.Board
