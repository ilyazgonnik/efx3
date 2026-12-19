import EFX.Defs

namespace EFX
variable {ι : Type} {v : Values ι} {X : Allocation ι} {t : ι → Good}

/-- A deletion can always be paid by the observer's favorite. -/
theorem whole_le_favorite (hv : Nonnegative v) (ht : Favorite v t)
    (hf : Fair v X) (i j : ι) :
    value (v i) (X j) ≤ value (v i) (X i) + v i (t i) := by
  by_cases hx : ∃ p, 0 < X j p
  · obtain ⟨p, hp⟩ := hx
    exact ((fair_iff _ _).mp hf i j p hp).trans (add_le_add (le_refl _) (ht _ _))
  · have hz : X j = 0 := by
      funext p
      exact Nat.eq_zero_of_not_pos (fun h => hx ⟨p, h⟩)
    rw [hz, value_zero]
    exact add_nonneg (value_nonneg (hv i) _) (hv i _)

/-- Restore one layer. The recipient of a new item can differ from the observer. -/
theorem restore (hv : Nonnegative v) (ht : Favorite v t)
    (hf : Fair v X) : Fair v (X + layer t) := by
  apply (fair_iff _ _).mpr
  intro i j p hp
  simp only [Pi.add_apply, layer, value_add, value_single]
  by_cases hold : 0 < X j p
  · have h := (fair_iff _ _).mp hf i j p hold
    have g := ht i (t j)
    linarith
  · have he : t j = p := by
      by_contra hne
      simp [layer, single, hne, hold] at hp
    rw [he]
    exact add_le_add (whole_le_favorite hv ht hf i j) (le_refl _)

variable [Fintype ι]

theorem add_layer {s : Bundle} (hv : Nonnegative v) (ht : Favorite v t)
    (hs : Solvable v s) : Solvable v (s + fans t) := by
  obtain ⟨X, hx, hf⟩ := hs
  unfold Complete at hx
  exact ⟨X + layer t, by rw [Complete, supply_add, hx]; rfl, restore hv ht hf⟩

/-- Induction on stock, with an arbitrary predicate on admissible inventories.
    Only the one-layer subtraction has to preserve that predicate. -/
theorem reduce_layers [Nonempty ι] (hv : Nonnegative v) (ht : Favorite v t)
    (P : Bundle → Prop)
    (closed : ∀ s, P s → fans t ≤ s → P (s - fans t))
    (exitCase : ∀ s, P s → (∃ c, s c < fans t c) → Solvable v s)
    (s : Bundle) (hs : P s) : Solvable v s := by
  by_cases h : ∃ c, s c < fans t c
  · exact exitCase s hs h
  have hle : fans t ≤ s := fun p => Nat.le_of_not_lt fun h' => h ⟨p, h'⟩
  have he : (s - fans t) + fans t = s := by
    funext p
    exact Nat.sub_add_cancel (hle p)
  have dec : size (s - fans t) < size s := by
    have h' := congrArg size he
    rw [size_add, size_fans] at h'
    have hc : 0 < Fintype.card ι := Fintype.card_pos
    omega
  have recSol := reduce_layers hv ht P closed exitCase (s - fans t) (closed s hs hle)
  have H := add_layer hv ht recSol
  rw [he] at H
  exact H
termination_by size s

/-- This is the nontrivial residual claim. All three stocks are strictly positive. -/
def ScarceCase (ι : Type) [Fintype ι] : Prop :=
  ∀ (v : Values ι) (s : Bundle), Positive v → (∀ p, 0 < s p) →
    Scarce v s → Solvable v s

def ThreeTypes (ι : Type) [Fintype ι] : Prop :=
  ∀ (v : Values ι) (s : Bundle), Positive v → Solvable v s

def ThreeTypesWithZeros (ι : Type) [Fintype ι] : Prop :=
  ∀ (v : Values ι) (s : Bundle), Nonnegative v → Solvable v s

end EFX
