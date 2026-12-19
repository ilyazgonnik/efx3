import EFX.MenuPlacement
import EFX.MenuPhysical

noncomputable section
namespace EFX.Board
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {h p y : ℝ} {U S V D : Finset ι}

namespace Menu
variable (H : P.Menu P.d h U S p y)
include H

theorem pays_title (unit : h ≤ (P.d : ℝ)+1)
    (full : ∀ i ∉ S, (i ∈ U → i ∈ V) ∧ (i ∈ V ∨ i ∈ D))
    (i : ι) : P.raised i 2 ≤ value (P.raised i) (P.batch V S D i) := by
  rw [P.batch_value]
  have nn := mul_nonneg (Nat.cast_nonneg (flag D i) (α := ℝ)) (P.pos i 0).le
  by_cases s : i ∈ S
  · rw [seed,if_pos s,value_add,value_single]
    exact (le_add_of_nonneg_right (value_nonneg (P.raised_nonneg i) _)).trans
      (le_add_of_nonneg_right nn)
  have cost := H.cover i
  have add : (h-P.d)*P.v i 0 ≤ P.v i 0 := mul_le_of_le_one_left (P.pos i 0).le (by linarith)
  rw [seed,value_add,value_parcel _ (flag U i),P.b_val] at cost
  rw [seed,value_add,value_parcel _ (flag V i),P.b_val]
  by_cases u : i ∈ U
  · have v := (full i s).1 u
    have fee : 1 ≤ charge U S p y i := by
      rw [charge,if_pos u,if_neg s]
      linarith only [H.lb]
    have le := le_mul_of_one_le_left (P.pos i 0).le fee
    rw [show flag U i = 1 from if_pos u] at cost
    rw [show flag V i = 1 from if_pos v]
    linarith only [cost,nn,le,add]
  rw [show flag U i = 0 from if_neg u,Nat.cast_zero,zero_mul,charge,if_neg u,zero_mul] at cost
  rcases (full i s).2 with v|d
  · rw [show flag V i = 1 from if_pos v,Nat.cast_one,one_mul]
    linarith only [cost,add,nn,show P.v i 0 ≤ big P.v 0 1 i from le_max_left _ _]
  rw [show flag D i = 1 from if_pos d,Nat.cast_one,one_mul]
  have b := mul_nonneg (Nat.cast_nonneg (flag V i) (α := ℝ))
    ((P.pos i 0).le.trans (show P.v i 0 ≤ big P.v 0 1 i from le_max_left _ _))
  linarith only [cost,b,add]

theorem partial_layer (unit : h ≤ (P.d : ℝ)+1)
    (lo : P.d * (P.Gᶜ \ S).card ≤ P.s 0)
    (hi : P.s 0 ≤ P.d * (P.Gᶜ \ S).card + (free S U).card) :
    Solvable P.v P.s := by
  let a := P.s 0 - P.d * (P.Gᶜ \ S).card
  obtain ⟨V,D,L⟩ := H.places (a := a) (by unfold a; omega)
  refine ⟨P.batch V S D,?_,(H.precise L.sub D).transfer
    (H.fair L.sub L.single L.separate (L.condition.imp_right (H.pays_title unit)))⟩
  obtain ⟨a',b,c⟩ := P.batch_stock V S D
  unfold Complete
  funext p
  have names : Names 0 1 2 := names_of_distinct (by decide) (by decide) (by decide)
  rcases names.cover p with rfl|rfl|rfl
  · rw [a',L.amount]; exact Nat.add_sub_of_le lo
  · rw [b,L.count,H.B]
  · rw [c,H.C]

end Menu
end EFX.Board
