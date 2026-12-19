import EFX.Defs

namespace EFX

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Choose an exact integral quota, with ties on either side of one threshold. -/
theorem selectTop [DecidableEq ι] (w : ι → ℝ) (k : ℕ)
    (hk : k ≤ (Finset.univ.filter fun i => 1 ≤ w i).card) :
    ∃ (S : Finset ι) (t : ℝ), S.card = k ∧ 1 ≤ t ∧
      (∀ i ∈ S, t ≤ w i) ∧ (∀ i ∉ S, w i ≤ t) := by
  classical
  induction k with
  | zero =>
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    refine ⟨∅, max 1 (w j), rfl, le_max_left _ _, by simp, ?_⟩
    exact fun i _ => (hj i (Finset.mem_univ _)).trans (le_max_right _ _)
  | succ k ih =>
    obtain ⟨S,t,hcard,_,hin,hout⟩ := ih (by omega)
    have hnot : ¬(Finset.univ.filter fun i => 1 ≤ w i) ⊆ S := by
      intro he
      have := Finset.card_le_card he
      omega
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hnot
    have hw := (Finset.mem_filter.mp hi).2
    let R := Finset.univ \ S
    have hr : i ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi'⟩
    obtain ⟨j,hj,hm⟩ := Finset.exists_max_image R w ⟨i,hr⟩
    have hj' := (Finset.mem_sdiff.mp hj).2
    refine ⟨insert j S, w j, by rw [Finset.card_insert_of_notMem hj', hcard],
      hw.trans (hm i hr), ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact le_rfl
      · exact (hout j hj').trans (hin l hl')
    · intro l hl
      exact hm l (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc =>
        hl (Finset.mem_insert_of_mem hc)⟩)

omit [Nonempty ι] in
theorem fans_card (t : ι → Good) (p : Good) :
    fans t p = (Finset.univ.filter fun i => t i = p).card := by
  simp [fans,supply,layer,single,Finset.sum_boole]

theorem selectFans [DecidableEq ι] {v : Values ι} (hv : Positive v)
    (a c : Good) (t : ι → Good) (ht : Favorite v t)
    (k : ℕ) (hk : k ≤ fans t c) :
    ∃ (S : Finset ι) (u : ℝ), S.card = k ∧ 1 ≤ u ∧
      (∀ i ∈ S, u * v i a ≤ v i c) ∧ (∀ i ∉ S, v i c ≤ u * v i a) := by
  classical
  let w : ι → ℝ := fun i => v i c / v i a
  have he : k ≤ (Finset.univ.filter fun i => 1 ≤ w i).card := by
    rw [fans_card] at hk
    refine hk.trans (Finset.card_le_card ?_)
    intro i hi
    have eq := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (le_div_iff₀ (hv i a)).mpr ?_⟩
    simpa [eq] using ht i a
  obtain ⟨S,u,hs,hu,hi,ho⟩ := selectTop w k he
  exact ⟨S,u,hs,hu,fun i h => (le_div_iff₀ (hv i a)).mp (hi i h),
    fun i h => (div_le_iff₀ (hv i a)).mp (ho i h)⟩

end EFX
