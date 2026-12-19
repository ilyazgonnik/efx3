import EFX.Prices
import EFX.Selection

namespace EFX

variable {ι : Type} [DecidableEq ι] {v : Values ι}

/-- Give c to the selected group. The others start empty. -/
def seed (S : Finset ι) (c : Good) : Allocation ι :=
  fun i => if i ∈ S then single c else 0

noncomputable def quote (S : Finset ι) (u : ℝ) : ι → ℝ :=
  fun i => if i ∈ S then u else 0

theorem seed_fair (hv : Nonnegative v) (S : Finset ι) (c : Good) :
    Fair v (seed S c) := by
  apply (fair_iff _ _).mpr
  intro i j p hp
  by_cases h : j ∈ S
  · have he : c = p := by
      by_contra hn
      simp [seed,h,single,hn] at hp
    have hh := value_nonneg (hv i) (seed S c i)
    rw [show seed S c j = single c by simp [seed,h], value_single, he]
    simpa [he] using add_le_add hh (le_refl (v i p))
  · simp [seed,h] at hp

theorem seed_prices (hv : Positive v) (S : Finset ι) (a c : Good) (u : ℝ)
    (hu : 1 ≤ u) (hin : ∀ i ∈ S, u * v i a ≤ v i c)
    (hout : ∀ i ∉ S, v i c ≤ u * v i a) :
    Prices v (seed S c) a (quote S u) := by
  have H (i j : ι) : value (v i) (seed S c j) ≤
      value (v i) (seed S c i) + (quote S u j - quote S u i) * v i a := by
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [seed,quote,hi,hj]
      · simp [seed,quote,hi,hj]
        linarith [hin i hi]
    · by_cases hj : j ∈ S
      · simpa [seed,quote,hi,hj] using hout i hi
      · simp [seed,quote,hi,hj]
  intro i j p hp
  rcases hp with rfl | hp
  · linarith [H i j]
  by_cases hj : j ∈ S
  · have he : c = p := by
      by_contra hn
      simp [seed,hj,single,hn] at hp
    subst p
    have hh : v i a ≤ u * v i a := le_mul_of_one_le_left (hv i a).le hu
    by_cases hi : i ∈ S
    · simp [seed,quote,hi,hj]
      exact hh.trans (hin i hi)
    · simp [seed,quote,hi,hj]
      linarith
  · simp [seed,hj] at hp

theorem seed_supply [Fintype ι] (S : Finset ι) (c : Good) :
    supply (seed S c) = parcel S.card c := by
  funext p
  have h : ∀ i, seed S c i p = if i ∈ S then single c p else 0 := by
    intro i
    by_cases hi : i ∈ S <;> simp [seed,hi]
  simp only [supply,h]
  by_cases e : c = p <;> simp [single,parcel,e]

variable [Fintype ι] [Nonempty ι]

/-- The scarce c stock is assigned to the top relative bidders.
    No condition is placed on the stock of the second good. -/
theorem two_scarce (hv : Positive v) (a c : Good) (t : ι → Good)
    (ht : Favorite v t) (k n : ℕ) (hk : k ≤ fans t c) :
    Solvable v (parcel k c + parcel n a) := by
  obtain ⟨S,u,hs,hu,hi,ho⟩ := selectFans hv a c t ht k hk
  have h := seed_prices hv S a c u hu hi ho
  obtain ⟨Y,Q,hY,hf,_⟩ := h.fill (positive_nonnegative hv)
    (seed_fair (positive_nonnegative hv) S c) n
  rw [seed_supply,hs] at hY
  exact ⟨Y,hY,hf⟩

end EFX
