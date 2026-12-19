import EFX.Reduction

namespace EFX

/-- An arbitrary naming of the three types. -/
structure Names (a b c : Good) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  cover : ∀ p, p = a ∨ p = b ∨ p = c

variable {a b c : Good} {ι : Type} {v w : Values ι} {X : Allocation ι}

theorem names_of_distinct (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Names a b c := by
  have H : ∀ x y z : Good, x ≠ y → x ≠ z → y ≠ z →
      ∀ p, p = x ∨ p = y ∨ p = z := by decide
  exact ⟨ab,ac,bc,H _ _ _ ab ac bc⟩

theorem Names.flip (n : Names a b c) : Names b a c :=
  names_of_distinct n.ab.symm n.bc n.ac

def triple (a b c : Good) (x y z : ℕ) : Bundle := parcel x a + parcel y b + parcel z c

theorem Names.fst (n : Names a b c) (x y z : ℕ) : triple a b c x y z a = x := by
  simp [triple,parcel,n.ab.symm,n.ac.symm]

theorem Names.snd (n : Names a b c) (x y z : ℕ) : triple a b c x y z b = y := by
  simp [triple,parcel,n.ab,n.bc.symm]

theorem Names.thd (n : Names a b c) (x y z : ℕ) : triple a b c x y z c = z := by
  simp [triple,parcel,n.ac,n.bc]

theorem Names.repr (n : Names a b c) (x : Bundle) : triple a b c (x a) (x b) (x c) = x := by
  funext p
  rcases n.cover p with rfl|rfl|rfl
  · exact n.fst _ _ _
  · exact n.snd _ _ _
  · exact n.thd _ _ _

theorem Names.utility (n : Names a b c) (u : Row) (x : Bundle) :
    value u x = (x a : ℝ) * u a + (x b : ℝ) * u b + (x c : ℝ) * u c := by
  have h := congrArg (value u) (n.repr x)
  simp only [triple,value_add,value_parcel] at h
  exact h.symm

/-- Transfer the solution from auxiliary rows. No observer owns a raised b.
A positive change in c is covered by the owner's copy. -/
theorem Names.transfer (n : Names a b c) (hf : Fair w X)
    (ha : ∀ i, v i a = w i a) (hb : ∀ i, v i b ≤ w i b)
    (hbOwn : ∀ i, 0 < X i b → v i b = w i b)
    (hc : ∀ i, X i c ≤ 1)
    (hcOwn : ∀ i, 0 < X i c → w i c ≤ v i c)
    (hcOut : ∀ i, X i c = 0 → v i c ≤ w i c) : Fair v X := by
  intro i j p hp
  let Y := erase (X j) p
  have h0 : value (w i) Y ≤ value (w i) (X i) := hf i j p hp
  have B : (X i b : ℝ) * w i b = (X i b : ℝ) * v i b := by
    by_cases hi : 0 < X i b
    · rw [hbOwn i hi]
    · simp [Nat.eq_zero_of_not_pos hi]
  have B' := mul_le_mul_of_nonneg_left (hb i) (Nat.cast_nonneg (Y b) (α := ℝ))
  have Yc : Y c ≤ 1 := (Nat.sub_le (X j c) (single p c)).trans (hc j)
  have C : (Y c : ℝ) * (v i c - w i c) ≤ (X i c : ℝ) * (v i c - w i c) := by
    by_cases hi : 0 < X i c
    · have hle : (Y c : ℝ) ≤ ↑(X i c) := by
        exact_mod_cast (show Y c ≤ X i c by omega)
      exact mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (hcOwn i hi))
    · have hz := Nat.eq_zero_of_not_pos hi
      rw [hz,Nat.cast_zero,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (hcOut i hz))
  change value (v i) Y ≤ value (v i) (X i)
  rw [n.utility,n.utility] at h0 ⊢
  rw [ha]
  linarith only [h0,B,B',C]

/-- Supporting prices suffice when the filler is cheapest in every auxiliary row. -/
theorem prices_of_support (a : Good) (P : ι → ℝ)
    (cheap : ∀ i p, w i a ≤ w i p)
    (support : ∀ i j, value (w i) (X j) ≤
        value (w i) (X i) + (P j - P i) * w i a) : Prices w X a P := by
  intro i j p _
  linarith only [cheap i p,support i j]

end EFX
