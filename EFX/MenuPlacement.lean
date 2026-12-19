import EFX.JumpMenu

/-! The last partial layer before the entire menu is affordable. The
number of B bonuses stays constant when moving one bonus away from C. -/
noncomputable section
namespace EFX.Board
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {h p y : ℝ} {U S V D : Finset ι}

def free (S U : Finset ι) := Sᶜ \ U

structure Places (G S U V D : Finset ι) (a : ℕ) : Prop where
  sub : V ⊆ G
  count : V.card = U.card
  amount : D.card = a
  single : Disjoint D S
  separate : Disjoint D V
  condition : Disjoint V S ∨
    ∀ i ∉ S, (i ∈ U → i ∈ V) ∧ (i ∈ V ∨ i ∈ D)

theorem Menu.places (H : P.Menu P.d h U S p y) {a : ℕ} (le : a ≤ (free S U).card) :
    ∃ V D, Places P.G S U V D a := by
  by_cases low : a + U.card ≤ Sᶜ.card
  · obtain ⟨V,_,sub,c⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) H.fit.le
    have v : V ⊆ Sᶜ := fun i j => Finset.mem_compl.mpr (Finset.mem_sdiff.mp (sub j)).2
    have cap : a ≤ (Sᶜ \ V).card := by rw [Finset.card_sdiff_of_subset v]; omega
    obtain ⟨D,_,d,cd⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) cap
    refine ⟨V,D,fun _ i => (Finset.mem_sdiff.mp (sub i)).1,c,cd,
      Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_,Or.inl (Finset.disjoint_left.mpr ?_)⟩
    · exact fun _ m => Finset.mem_compl.mp (Finset.mem_sdiff.mp (d m)).1
    · exact fun _ m => (Finset.mem_sdiff.mp (d m)).2
    · exact fun _ m => Finset.mem_compl.mp (v m)
  let b := Sᶜ.card - a
  have eq : free S U = Sᶜ \ (U \ S) := by
    ext i
    by_cases m : i ∈ S <;> simp [free,m]
  have sub : U \ S ⊆ Sᶜ := fun _ m => Finset.mem_compl.mpr (Finset.mem_sdiff.mp m).2
  have l : (U \ S).card ≤ b := by
    rw [eq,Finset.card_sdiff_of_subset sub] at le
    have := Finset.card_le_card sub
    dsimp [b]
    omega
  have cap : b ≤ U.card := by unfold b; omega
  have g : U \ S ⊆ P.G \ S :=
    fun _ m => Finset.mem_sdiff.mpr ⟨H.sub (Finset.mem_sdiff.mp m).1,(Finset.mem_sdiff.mp m).2⟩
  obtain ⟨R,old,fr,cr⟩ := Finset.exists_subsuperset_card_eq g l (cap.trans H.fit.le)
  have room : U.card - b ≤ (U ∩ S).card := by
    have := Finset.card_sdiff_add_card_inter U S
    omega
  obtain ⟨W,_,w,cw⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) room
  let D := Sᶜ \ R
  have no : Disjoint R W :=
    Finset.disjoint_left.mpr fun _ m n => (Finset.mem_sdiff.mp (fr m)).2 (Finset.mem_inter.mp (w n)).2
  refine ⟨R ∪ W,D,?_,?_,?_,Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_,Or.inr ?_⟩
  · intro i e
    rcases Finset.mem_union.mp e with m|m
    · exact (Finset.mem_sdiff.mp (fr m)).1
    · exact H.sub (Finset.mem_inter.mp (w m)).1
  · rw [Finset.card_union_of_disjoint no,cr,cw]; omega
  · have vr : R ⊆ Sᶜ := fun i j => Finset.mem_compl.mpr (Finset.mem_sdiff.mp (fr j)).2
    have cap' : a ≤ Sᶜ.card := le.trans (Finset.card_le_card Finset.sdiff_subset)
    unfold D
    rw [Finset.card_sdiff_of_subset vr,cr]
    unfold b
    omega
  · exact fun _ m => Finset.mem_compl.mp (Finset.mem_sdiff.mp m).1
  · intro i e m
    rcases Finset.mem_union.mp m with z|z
    · exact (Finset.mem_sdiff.mp e).2 z
    exact Finset.mem_compl.mp (Finset.mem_sdiff.mp e).1 (Finset.mem_inter.mp (w z)).2
  · intro i s
    refine ⟨fun m => Finset.mem_union_left _ (old (Finset.mem_sdiff.mpr ⟨m,s⟩)),?_⟩
    by_cases r : i ∈ R
    · exact Or.inl (Finset.mem_union_left _ r)
    exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr s,r⟩)

end EFX.Board
