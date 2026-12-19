import EFX.TopSet

/-!
At fixed prices the upper quota is exact. When a single upper role moves
to another agent, the minimum number of C recipients rises by at most one.
This remains true with arbitrary ties in the upper scores and C comparisons.
-/
noncomputable section
namespace EFX.Quota
variable {ι : Type} [DecidableEq ι]
variable {G U V S T : Finset ι} {w D : ι → ℝ} {i j : ι} {y : ℝ} {k : ℕ}

def cost (U : Finset ι) (y : ℝ) (i : ι) := if i ∈ U then y else 0
def must (G : Finset ι) (D : ι → ℝ) (y : ℝ) (U : Finset ι) :=
  G.filter fun i => cost U y i < D i
def may (G : Finset ι) (D : ι → ℝ) (y : ℝ) (U : Finset ι) :=
  G.filter fun i => cost U y i ≤ D i

structure Accept (G : Finset ι) (D : ι → ℝ) (y : ℝ) (U S : Finset ι) : Prop where
  sub : S ⊆ G
  take : ∀ i ∈ S, cost U y i ≤ D i
  leave : ∀ i ∈ G, i ∉ S → D i ≤ cost U y i

theorem bounds : must G D y U ⊆ may G D y U := by
  intro i h
  obtain ⟨m,n⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨m,n.le⟩

theorem accept_iff : Accept G D y U S ↔ must G D y U ⊆ S ∧ S ⊆ may G D y U := by
  constructor
  · intro H
    constructor
    · intro i hi
      obtain ⟨ig,a⟩ := Finset.mem_filter.mp hi
      by_contra h
      exact (not_le.mpr a) (H.leave i ig h)
    · exact fun i hi => Finset.mem_filter.mpr ⟨H.sub hi,H.take i hi⟩
  · rintro ⟨low,high⟩
    refine ⟨fun i hi => (Finset.mem_filter.mp (high hi)).1,
      fun i hi => (Finset.mem_filter.mp (high hi)).2,?_⟩
    intro i ig ni
    exact le_of_not_gt fun h => ni (low (Finset.mem_filter.mpr ⟨ig,h⟩))

theorem must_accept : Accept G D y U (must G D y U) :=
  accept_iff.mpr ⟨Finset.Subset.refl _,bounds⟩

theorem may_accept : Accept G D y U (may G D y U) :=
  accept_iff.mpr ⟨bounds,Finset.Subset.refl _⟩

theorem between (low : (must G D y U).card ≤ k) (high : k ≤ (may G D y U).card) :
    ∃ S, S.card = k ∧ Accept G D y U S := by
  obtain ⟨S,a,b,c⟩ := Finset.exists_subsuperset_card_eq bounds low high
  exact ⟨S,c,accept_iff.mpr ⟨a,b⟩⟩

theorem unit_step (hy : 0 ≤ y) :
    (must G D y (insert j (U.erase i))).card ≤ (must G D y U).card + 1 := by
  apply le_trans _ (Finset.card_insert_le i (must G D y U))
  apply Finset.card_le_card
  intro x hx
  obtain ⟨g,h⟩ := Finset.mem_filter.mp hx
  by_cases e : x = i
  · exact Finset.mem_insert.mpr (Or.inl e)
  apply Finset.mem_insert_of_mem
  refine Finset.mem_filter.mpr ⟨g,lt_of_le_of_lt ?_ h⟩
  by_cases xu : x ∈ U
  · have hx : x ∈ insert j (U.erase i) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,xu⟩)
    simp [cost,xu,hx]
  · rw [cost,if_neg xu,cost]
    split <;> first | exact hy | exact le_rfl

/-- Interpolation between any two maximizers at the same parameter. -/
theorem interpolate (hy : 0 ≤ y) (B : Top G w V) (hi : k ≤ (may G D y V).card)
    (U : Finset ι) (A : Top G w U) (eq : U.card = V.card)
    (lo : (must G D y U).card ≤ k) :
    ∃ W S, W.card = V.card ∧ Top G w W ∧ S.card = k ∧ Accept G D y W S := by
  by_cases ea : k ≤ (may G D y U).card
  · obtain ⟨S,c,h⟩ := between lo ea
    exact ⟨U,S,eq,A,c,h⟩
  have ne : U ≠ V := by intro e; rw [e] at ea; exact ea hi
  have m : ¬ U ⊆ V := fun s => ne (Finset.eq_of_subset_of_card_le s eq.ge)
  have n : ¬ V ⊆ U := fun s => ne (Finset.eq_of_subset_of_card_le s eq.le).symm
  obtain ⟨i,iu,iv⟩ := Finset.not_subset.mp m
  obtain ⟨j,jv,ju⟩ := Finset.not_subset.mp n
  let W := insert j (U.erase i)
  have hW : W.card = V.card := by
    have out : j ∉ U.erase i := fun l => ju (Finset.mem_erase.mp l).2
    have pos := Finset.card_pos.mpr (show U.Nonempty from ⟨i,iu⟩)
    unfold W
    rw [Finset.card_insert_of_notMem out,Finset.card_erase_of_mem iu]
    omega
  have next : (must G D y W).card ≤ k := by
    apply le_trans (unit_step hy)
    have b : (must G D y U).card ≤ (may G D y U).card := Finset.card_le_card bounds
    omega
  have dec : (W \ V).card < (U \ V).card := distance iu iv jv
  exact interpolate hy B hi W (A.swap B iu iv ju jv) hW next
termination_by (U \ V).card
decreasing_by exact dec

end EFX.Quota
