import EFX.Defs

namespace EFX
variable {ι : Type} {v : Values ι} {X : Allocation ι} {P : ι → ℝ}
variable {a : Good}

/-- The price comparison required after appending one copy of a.
It also covers the case that the removed item is cheaper than a. -/
def Prices (v : Values ι) (X : Allocation ι) (a : Good) (P : ι → ℝ) : Prop :=
  ∀ i j p, p = a ∨ 0 < X j p →
    value (v i) (X j) + v i a ≤
      value (v i) (X i) + v i p + (P j - P i) * v i a

def parcel (n : ℕ) (a : Good) : Bundle := fun p => if a = p then n else 0

@[simp] theorem parcel_zero (a : Good) : parcel 0 a = 0 := by
  funext p
  simp [parcel]

theorem parcel_succ (n : ℕ) (a : Good) :
    parcel (n+1) a = parcel n a + single a := by
  funext p
  by_cases h : a = p <;> simp [parcel, single, h]

theorem value_parcel (w : Row) (n : ℕ) (a : Good) :
    value w (parcel n a) = (n : ℝ) * w a := by
  simp [value, parcel, ite_mul]

section
variable [DecidableEq ι]

def give (X : Allocation ι) (a : Good) (k : ι) : Allocation ι :=
  fun j => if j = k then X j + single a else X j

noncomputable def bump (P : ι → ℝ) (k : ι) : ι → ℝ :=
  fun j => P j + if j = k then 1 else 0

theorem value_give (w : Row) (X : Allocation ι) (a : Good) (k j : ι) :
    value w (give X a k j) = value w (X j) + (if j = k then 1 else 0 : ℝ) * w a := by
  by_cases h : j = k <;> simp [give, h, value_add]

theorem give_support (k j : ι) (p : Good)
    (hp : 0 < give X a k j p) : p = a ∨ 0 < X j p := by
  by_cases e : p = a
  · exact Or.inl e
  right
  by_cases h : j = k <;> simpa [give, h, single, Ne.symm e] using hp

theorem Prices.give (h : Prices v X a P) (k : ι) :
    Prices v (EFX.give X a k) a (bump P k) := by
  intro i j p hp
  have h' := h i j p (hp.elim Or.inl (give_support k j p))
  rw [value_give, value_give]
  unfold bump
  linarith only [h']

theorem Prices.fair_give (h : Prices v X a P) (hv : Nonnegative v)
    (hf : Fair v X) (k : ι) (hk : ∀ i, P k ≤ P i) :
    Fair v (EFX.give X a k) := by
  apply (fair_iff _ _).mpr
  intro i j p hp
  have hu : value (v i) (X i) ≤ value (v i) (EFX.give X a k i) := by
    rw [value_give]
    split <;> simp [hv i a]
  by_cases hj : j = k
  · subst j
    have h' := h i k p (give_support k k p hp)
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hk i)) (hv i a)
    rw [value_give, if_pos rfl, one_mul]
    linarith only [h', hu, hh]
  · have hp' : 0 < X j p := by simpa [EFX.give, hj] using hp
    have h' := (fair_iff _ _).mp hf i j p hp'
    simpa [EFX.give, hj] using h'.trans (add_le_add hu (le_refl (v i p)))

theorem supply_give [Fintype ι] (X : Allocation ι) (a : Good) (k : ι) :
    supply (give X a k) = supply X + single a := by
  funext p
  have h : ∀ j, give X a k j p = X j p + if j = k then single a p else 0 := by
    intro j
    by_cases hj : j = k <;> simp [give,hj]
  simp [supply,h,Finset.sum_add_distrib]

end

/-- Arbitrarily many copies can be placed, with prices changing during the construction. -/
theorem Prices.fill [Fintype ι] [Nonempty ι] (h : Prices v X a P) (hv : Nonnegative v)
    (hf : Fair v X) (n : ℕ) :
    ∃ (Y : Allocation ι) (Q : ι → ℝ), supply Y = supply X + parcel n a ∧
      Fair v Y ∧ Prices v Y a Q ∧ (∀ i p, p ≠ a → Y i p = X i p) := by
  classical
  induction n with
  | zero => exact ⟨X, P, by simp, hf, h, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨Y, Q, hs, hy, hq, fixed⟩ := ih
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ Q Finset.univ_nonempty
    refine ⟨EFX.give Y a k, bump Q k, ?_, hq.fair_give hv hy k
      (fun i => hk i (Finset.mem_univ _)), hq.give k, ?_⟩
    · rw [supply_give, hs, parcel_succ, add_assoc]
    · intro i p hp
      rw [← fixed i p hp]
      by_cases hi : i = k <;> simp [EFX.give, hi, single, Ne.symm hp]

end EFX
