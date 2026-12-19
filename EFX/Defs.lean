import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Goods are types, not individual copies. All supplies and allocations are integral. -/

namespace EFX

abbrev Good := Fin 3
abbrev Bundle := Good → ℕ
abbrev Row := Good → ℝ
abbrev Values (ι : Type) := ι → Row
abbrev Allocation (ι : Type) := ι → Bundle

variable {ι : Type}

noncomputable def value (w : Row) (x : Bundle) : ℝ :=
  ∑ p, (x p : ℝ) * w p

def single (p : Good) : Bundle := fun q => if p = q then 1 else 0

def erase (x : Bundle) (p : Good) : Bundle := x - single p

def Positive (v : Values ι) : Prop := ∀ i p, 0 < v i p

def Nonnegative (v : Values ι) : Prop := ∀ i p, 0 ≤ v i p

def Fair (v : Values ι) (X : Allocation ι) : Prop :=
  ∀ i j p, 0 < X j p → value (v i) (erase (X j) p) ≤ value (v i) (X i)

def supply [Fintype ι] (X : Allocation ι) : Bundle := fun p => ∑ i, X i p

def Complete [Fintype ι] (s : Bundle) (X : Allocation ι) : Prop := supply X = s

def Solvable [Fintype ι] (v : Values ι) (s : Bundle) : Prop :=
  ∃ X, Complete s X ∧ Fair v X

def Favorite (v : Values ι) (t : ι → Good) : Prop := ∀ i p, v i p ≤ v i (t i)

def layer (t : ι → Good) : Allocation ι := fun i => single (t i)

def fans [Fintype ι] (t : ι → Good) : Bundle := supply (layer t)

def size (s : Bundle) : ℕ := ∑ p, s p

def Scarce (v : Values ι) [Fintype ι] (s : Bundle) : Prop :=
  ∃ (t : ι → Good) (c : Good), Favorite v t ∧ s c < fans t c

def FewTypes (s : Bundle) : Prop := ∃ c, s c = 0

theorem value_add (w : Row) (x y : Bundle) :
    value w (x + y) = value w x + value w y := by
  simp [value, add_mul, Finset.sum_add_distrib]

@[simp] theorem value_zero (w : Row) : value w 0 = 0 := by simp [value]

@[simp] theorem value_single (w : Row) (p : Good) :
    value w (single p) = w p := by
  simp [value, single, ite_mul]

theorem erased_plus (x : Bundle) (p : Good) (h : 0 < x p) :
    erase x p + single p = x := by
  funext q
  by_cases e : p = q
  · subst q
    simp [erase, single]
    omega
  · simp [erase, single, e]

theorem value_erase (w : Row) (x : Bundle) (p : Good) (h : 0 < x p) :
    value w (erase x p) + w p = value w x := by
  rw [← value_single w p, ← value_add, erased_plus x p h]

theorem fair_iff (v : Values ι) (X : Allocation ι) :
    Fair v X ↔ ∀ i j p, 0 < X j p →
      value (v i) (X j) ≤ value (v i) (X i) + v i p := by
  constructor
  · intro h i j p hp
    rw [← value_erase (v i) (X j) p hp]
    exact add_le_add (h i j p hp) le_rfl
  · intro h i j p hp
    have h' := h i j p hp
    rw [← value_erase (v i) (X j) p hp] at h'
    exact le_of_add_le_add_right h'

theorem value_nonneg {w : Row} (hw : ∀ p, 0 ≤ w p) (x : Bundle) :
    0 ≤ value w x := by
  exact Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (hw p)

theorem positive_nonnegative {v : Values ι} (hv : Positive v) : Nonnegative v :=
  fun i p => (hv i p).le

theorem favorite_exists (v : Values ι) : ∃ t, Favorite v t := by
  classical
  have aux : ∀ i, ∃ p, ∀ q, v i q ≤ v i p := by
    intro i
    obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (v i) Finset.univ_nonempty
    exact ⟨p, fun q => hp q (Finset.mem_univ _)⟩
  exact ⟨fun i => (aux i).choose, fun i => (aux i).choose_spec⟩

theorem supply_add [Fintype ι] (X Y : Allocation ι) :
    supply (X + Y) = supply X + supply Y := by
  funext p
  simp [supply, Finset.sum_add_distrib]

theorem size_add (x y : Bundle) : size (x + y) = size x + size y := by
  simp [size, Finset.sum_add_distrib]

theorem size_fans [Fintype ι] (t : ι → Good) :
    size (fans t) = Fintype.card ι := by
  unfold size fans supply
  rw [Finset.sum_comm]
  simp [layer, single]

end EFX
