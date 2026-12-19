import EFX.BookStock

/-!
Reaching a target price with whole units. The seed may fail EFX.
Its unpadded deletions need only be paid at the final utilities.
-/
noncomputable section
namespace EFX
variable {ι : Type} {v : Values ι} {a : Good} {X : Allocation ι} {p : ι → ℝ}

def due (p : ι → ℝ) (c : ℝ) (i : ι) := ⌈c - p i⌉₊
def totalPrice (p : ι → ℝ) (x : ι → ℕ) (i : ι) := p i + x i

theorem due_pays (p : ι → ℝ) (c : ℝ) (i : ι) :
    c ≤ totalPrice p (due p c) i := by
  unfold totalPrice due
  linarith only [Nat.le_ceil (c-p i)]

theorem due_min {c : ℝ} {i : ι} (z : 0 < due p c i) :
    totalPrice p (due p c) i < c+1 := by
  have g : 0 < c-p i := Nat.ceil_pos.mp z
  unfold totalPrice due
  linarith only [Nat.ceil_lt_add_one g.le]

theorem padded_value (w : Row) (Y : Allocation ι) (a : Good) (x : ι → ℕ) (i : ι) :
    value w (padded Y a x i) = value w (Y i) + x i * w a := by
  rw [padded,value_add,value_parcel]

theorem padded_fix (Y : Allocation ι) (a : Good) (x : ι → ℕ) (i : ι) (b : Good)
    (h : b ≠ a) : padded Y a x i b = Y i b := by simp [padded,parcel,Ne.symm h]

theorem padded_amount [Fintype ι] (Y : Allocation ι) (a : Good) (x : ι → ℕ) :
    supply (padded Y a x) = supply Y + parcel (∑ i, x i) a := by
  funext b
  by_cases e : a = b <;> simp [supply,padded,parcel,e,Finset.sum_add_distrib]

theorem Prices.pad (H : Prices v X a p) (x : ι → ℕ) :
    Prices v (padded X a x) a (totalPrice p x) := by
  intro i j b h
  have hh : b = a ∨ 0 < X j b := by
    by_cases e : b = a
    · exact Or.inl e
    exact Or.inr (by rw [← padded_fix X a x j b e]; exact h.resolve_left e)
  rw [padded_value,padded_value,totalPrice,totalPrice]
  linarith only [H i j b hh]

theorem Prices.reach (H : Prices v X a p) (nn : Nonnegative v) (c : ℝ)
    (old : ∀ i j b, 0 < X j b →
      value (v i) (erase (X j) b) ≤ value (v i) (padded X a (due p c) i)) :
    Fair v (padded X a (due p c)) := by
  apply (fair_iff _ _).mpr
  intro i j b hb
  by_cases pos : 0 < due p c j
  · have g := H.pad (due p c) i j b (Or.inr hb)
    have z : totalPrice p (due p c) j - totalPrice p (due p c) i ≤ 1 := by
      linarith only [due_min pos,due_pays p c i]
    linarith only [g,mul_le_of_le_one_left (nn i a) z]
  have eq : padded X a (due p c) j = X j := by simp [padded,Nat.eq_zero_of_not_pos pos]
  rw [eq] at hb ⊢
  rw [← value_erase (v i) _ _ hb]
  exact add_le_add (old i j b hb) le_rfl

theorem Prices.finish [Fintype ι] [Nonempty ι] (H : Prices v X a p)
    (nn : Nonnegative v) (c : ℝ) (s : Bundle)
    (old : ∀ i j b, 0 < X j b →
      value (v i) (erase (X j) b) ≤ value (v i) (padded X a (due p c) i))
    (budget : supply X a + ∑ i, due p c i ≤ s a)
    (exactStock : ∀ b, b ≠ a → supply X b = s b) :
    ∃ Y, Complete s Y ∧ Fair v Y ∧ ∀ i b, b ≠ a → Y i b = X i b := by
  classical
  let n := s a - (supply X a + ∑ i, due p c i)
  obtain ⟨Y,Q,sup,hf,_,fixed⟩ :=
    (H.pad _).fill nn (H.reach nn c old) n
  refine ⟨Y,?_,hf,fun i b h => (fixed i b h).trans (padded_fix X a _ i b h)⟩
  unfold Complete
  rw [sup,padded_amount]
  funext b
  by_cases e : b = a
  · subst b
    simp only [Pi.add_apply,parcel]
    exact Nat.add_sub_of_le budget
  simp [parcel,Ne.symm e,exactStock b e]

end EFX
