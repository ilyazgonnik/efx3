import EFX.Defs

/-! Extension and exchange of sets of upper positions. -/
namespace EFX.Quota
variable {ι : Type} [DecidableEq ι]
variable {G U V : Finset ι} {w : ι → ℝ} {i j : ι}

structure Top (G : Finset ι) (w : ι → ℝ) (U : Finset ι) : Prop where
  sub : U ⊆ G
  best : ∀ i ∈ U, ∀ j ∈ G, j ∉ U → w j ≤ w i

theorem Top.extend (H : Top G w U) {e : ℕ} (lower : U.card ≤ e) (upper : e ≤ G.card) :
    ∃ V, U ⊆ V ∧ V.card = e ∧ Top G w V := by
  induction e, lower using Nat.le_induction with
  | base => exact ⟨U,Finset.Subset.refl _,rfl,H⟩
  | succ e he ih =>
    obtain ⟨W,sub,card,T⟩ := ih (by omega)
    have miss : ¬ G ⊆ W := by
      intro incl
      have := Finset.card_le_card incl
      omega
    obtain ⟨i,ig,iw⟩ := Finset.not_subset.mp miss
    have ne : (G \ W).Nonempty := ⟨i,Finset.mem_sdiff.mpr ⟨ig,iw⟩⟩
    obtain ⟨j,hj,best⟩ := Finset.exists_max_image _ w ne
    obtain ⟨jg,jw⟩ := Finset.mem_sdiff.mp hj
    refine ⟨insert j W,fun _ h => Finset.mem_insert_of_mem (sub h),
      by rw [Finset.card_insert_of_notMem jw,card],?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|mem
      · exact jg
      · exact T.sub mem
    · intro x hx y yg yo
      have yw : y ∉ W := fun mem => yo (Finset.mem_insert_of_mem mem)
      rcases Finset.mem_insert.mp hx with rfl|mem
      · exact best y (Finset.mem_sdiff.mpr ⟨yg,yw⟩)
      · exact T.best x mem y yg yw

theorem choose (G : Finset ι) (w : ι → ℝ) {e : ℕ} (le : e ≤ G.card) :
    ∃ U, U.card = e ∧ Top G w U := by
  have z : Top G w ∅ := ⟨Finset.empty_subset _,by simp⟩
  obtain ⟨U,_,c,t⟩ := z.extend (by simp) le
  exact ⟨U,c,t⟩

theorem Top.swap (A : Top G w U) (B : Top G w V)
    (iu : i ∈ U) (iv : i ∉ V) (ju : j ∉ U) (jv : j ∈ V) :
    Top G w (insert j (U.erase i)) := by
  have eq : w i = w j :=
    le_antisymm (B.best j jv i (A.sub iu) iv) (A.best i iu j (B.sub jv) ju)
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|mem
    · exact B.sub jv
    · exact A.sub (Finset.mem_erase.mp mem).2
  · intro x hx y yg yo
    have val : w y ≤ w i := by
      by_cases e : y = i
      · rw [e]
      exact A.best i iu y yg (fun h => yo (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨e,h⟩)))
    apply val.trans
    rw [eq]
    rcases Finset.mem_insert.mp hx with rfl|mem
    · exact le_rfl
    · exact A.best x (Finset.mem_erase.mp mem).2 j (B.sub jv) ju

theorem distance (iu : i ∈ U) (iv : i ∉ V) (jv : j ∈ V) :
    (insert j (U.erase i) \ V).card < (U \ V).card := by
  have sub : insert j (U.erase i) \ V ⊆ (U \ V).erase i := by
    intro x hx
    obtain ⟨xu,xv⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_insert.mp xu with rfl | mem
    · exact (xv jv).elim
    obtain ⟨e,xmem⟩ := Finset.mem_erase.mp mem
    exact Finset.mem_erase.mpr ⟨e,Finset.mem_sdiff.mpr ⟨xmem,xv⟩⟩
  exact lt_of_le_of_lt (Finset.card_le_card sub)
    (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨iu,iv⟩))

theorem Top.price (T : Top G w U) (short : U.card < G.card) :
    ∃ p, (∀ i ∈ U, p ≤ w i) ∧ (∀ i ∈ G, i ∉ U → w i ≤ p) := by
  have n : ¬ G ⊆ U := fun h => (not_le.mpr short) (Finset.card_le_card h)
  obtain ⟨j,jg,ju⟩ := Finset.not_subset.mp n
  have ne : (G \ U).Nonempty := ⟨j,Finset.mem_sdiff.mpr ⟨jg,ju⟩⟩
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image _ w ne
  obtain ⟨ig,iu⟩ := Finset.mem_sdiff.mp hi
  exact ⟨w i,fun x xh => T.best x xh i ig iu,
    fun x xg xu => h x (Finset.mem_sdiff.mpr ⟨xg,xu⟩)⟩

end EFX.Quota
