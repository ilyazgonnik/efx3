import EFX.DeepGeometry

/-! Ordering ties at an integral A height. The F order is reversed
between the two trials. All G slots come last at equal prices. -/
noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)

omit [DecidableEq ι] in
theorem c_scale (i : ι) : P.Cval i * P.v i 0 = P.raised i 2 := by
  have h := P.cap_value i
  rw [capped,sub_mul,mul_assoc,P.Rc] at h
  unfold Cval
  linarith only [h]

theorem core_cost (Z : Finset ι) (u ν : ℕ) (U T : Finset ι) (i j : ι) :
    value (P.raised i) (P.core Z u ν U T j) = P.cost Z u ν U T i j * P.v i 0 := by
  rw [core,value_add,value_parcel,value_parcel,P.b_val,cost,add_mul,
    mul_assoc,P.Rc,mul_assoc,P.c_scale]

variable {P} {Z U T : Finset ι} {u ν m n : ℕ} {π : ι → ℝ}

namespace Plan
variable (H : P.Plan Z u ν U T π) {i j : ι}
include H

theorem fStrong (g : i ∉ P.G) (z : i ∈ Z) : (P.d : ℝ) ≤ P.Cval i :=
  (H.winner i z g).trans (le_max_right _ _)

theorem fWeak (g : i ∉ P.G) (z : i ∉ Z) : P.Cval i ≤ (P.d : ℝ) + 1 :=
  max_le (by linarith only [P.unit]) (H.other i z g)

theorem fromF (gi : i ∉ P.G) (gj : j ∈ P.G)
    (h : P.cost Z u ν U T i i + m < P.cost Z u ν U T i j + n) :
    Before (P.quote Z u ν π i + m) (P.order Z ν i)
      (P.quote Z u ν π j + n) (P.order Z ν j) := by
  have depth := H.price.unit
  have le : (ν : ℝ) ≤ 1 := by exact_mod_cast depth
  apply before_of_le _ (by unfold order; rw [if_neg gi,if_pos gj]; split <;> omega)
  rw [H.costF i gi,cost,P.outside gi,mul_one] at h
  rw [quote,if_neg gi]
  let l := P.units u ν U T j
  by_cases title : j ∈ T
  · have price : (l : ℝ)+P.d ≤ P.quote Z u ν π j := H.price_high gj title
    rw [show flag (P.ownersAt Z T) j = 1 from if_pos ((H.inG gj).mpr title),
      Nat.cast_one,one_mul] at h
    by_cases z : i ∈ Z
    · rw [if_pos z] at h ⊢
      have int : m < l+n := by
        have aux : (m : ℝ) < (l : ℝ)+n := by unfold l; linarith only [h]
        exact_mod_cast aux
      have step : (m : ℝ)+1 ≤ (l : ℝ)+n := by exact_mod_cast (show m+1 ≤ l+n from int)
      linarith only [price,step,le]
    · rw [if_neg z] at h ⊢
      have int : m < l+P.d+n+1 := by
        have aux : (m : ℝ) < (l : ℝ)+P.d+n+1 := by unfold l; linarith only [h,H.fWeak gi z]
        exact_mod_cast aux
      have step : (m : ℝ) ≤ (l : ℝ)+P.d+n := by exact_mod_cast (show m ≤ l+P.d+n by omega)
      linarith only [price,step]
  · have price : (l : ℝ)-1+ν ≤ P.quote Z u ν π j := H.price_low gj title
    have no : j ∉ P.ownersAt Z T := fun hc => title ((H.inG gj).mp hc)
    rw [show flag (P.ownersAt Z T) j = 0 from if_neg no,
      Nat.cast_zero,zero_mul] at h
    by_cases z : i ∈ Z
    · rw [if_pos z] at h ⊢
      have int : P.d+m < l+n := by
        have aux : (P.d : ℝ)+m < (l : ℝ)+n := by unfold l; linarith only [h,H.fStrong gi z]
        exact_mod_cast aux
      have step : (P.d : ℝ)+m+1 ≤ (l : ℝ)+n := by
        exact_mod_cast (show P.d+m+1 ≤ l+n from int)
      linarith only [price,step]
    · rw [if_neg z] at h ⊢
      have int : m < l+n := by
        have aux : (m : ℝ) < (l : ℝ)+n := by unfold l; linarith only [h]
        exact_mod_cast aux
      have step : (m : ℝ)+1 ≤ (l : ℝ)+n := by exact_mod_cast (show m+1 ≤ l+n from int)
      linarith only [price,step,Nat.cast_nonneg ν (α := ℝ)]

theorem withinF (gi : i ∉ P.G) (gj : j ∉ P.G)
    (h : P.cost Z u ν U T i i + m < P.cost Z u ν U T i j + n) :
    Before (P.quote Z u ν π i + m) (P.order Z ν i)
      (P.quote Z u ν π j + n) (P.order Z ν j) := by
  rw [H.costF i gi,H.costF i gj] at h
  have cap := H.price.unit
  unfold quote order
  simp only [if_neg gi,if_neg gj]
  by_cases zi : i ∈ Z <;> by_cases zj : j ∈ Z <;>
    simp only [zi,zj,if_true,if_false] at h ⊢
  · exact Or.inl (by linarith)
  · have int : P.d+m < n := by
      have e : (P.d : ℝ)+m < n := by linarith only [h,H.fStrong gi zi]
      exact_mod_cast e
    have step : (P.d : ℝ)+m+1 ≤ n := by exact_mod_cast (show P.d+m+1 ≤ n from int)
    by_cases ν0 : ν = 0
    · rw [ν0,Nat.cast_zero]
      exact Or.inl (by linarith)
    · rw [show ν = 1 by omega,Nat.cast_one]
      exact before_of_le (by linarith) (by decide)
  · have int : m < P.d+n+1 := by
      have e : (m : ℝ) < (P.d : ℝ)+n+1 := by linarith only [h,H.fWeak gi zi]
      exact_mod_cast e
    have step : (m : ℝ) ≤ (P.d : ℝ)+n := by
      exact_mod_cast (show m ≤ P.d+n by omega)
    by_cases ν0 : ν = 0
    · rw [ν0,Nat.cast_zero]
      exact before_of_le (by linarith) (by decide)
    · rw [show ν = 1 by omega,Nat.cast_one]
      exact Or.inl (by linarith)
  · exact Or.inl h

theorem fromG (gi : i ∈ P.G)
    (h : P.cost Z u ν U T i i + m < P.cost Z u ν U T i j + n) :
    P.quote Z u ν π i + m < P.quote Z u ν π j + n := by
  rw [quote,if_pos gi,quote]
  by_cases gj : j ∈ P.G
  · rw [if_pos gj]
    linarith only [h,H.compareG gi gj]
  rw [if_neg gj]
  rw [H.costF i gj] at h
  obtain ⟨a,b⟩ := H.bothG gi
  by_cases zj : j ∈ Z
  · rw [if_pos zj] at h ⊢
    have depth : (P.d : ℝ)+ν ≤ u := by exact_mod_cast H.depth
    have le := mul_le_mul_of_nonneg_left (P.one_R i) (sub_nonneg.mpr depth)
    linarith only [h,le,b]
  · rw [if_neg zj] at h ⊢
    have le := mul_le_mul_of_nonneg_left (P.one_R i) (Nat.cast_nonneg u (α := ℝ))
    linarith only [h,le,a]

theorem guides :
    Guides P.raised (P.core Z u ν U T) 0 (P.quote Z u ν π) (P.order Z ν) := by
  intro i j m n h
  rw [P.core_cost,P.core_cost,P.a_val,← add_mul,← add_mul] at h
  have lt := lt_of_mul_lt_mul_right h (P.pos i 0).le
  by_cases gi : i ∈ P.G
  · exact Or.inl (H.fromG gi lt)
  by_cases gj : j ∈ P.G
  · exact H.fromF gi gj lt
  exact H.withinF gi gj lt

end Plan
end EFX.Board
