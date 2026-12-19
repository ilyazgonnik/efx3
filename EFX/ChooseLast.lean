import EFX.LastLayer

/-! Select the recipients of a common last layer.
Either both ordinary groups can be covered, or reserve every remaining
ordinary position for the plentiful good before paying any extra to C. -/
namespace EFX.Last
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {v : Values ι} {a b c : Good} {d q x y : ℕ} {G Z A B : Finset ι}

theorem reverse (L : Layout Gᶜ Z B A d q) : Layout G Z A B d q := by
  refine ⟨L.sep.symm,?_,?_⟩
  · intro j z w
    obtain ⟨m,f⟩ := L.giveB j z w
    refine ⟨Finset.mem_compl.mp m,?_⟩
    intro i n
    rcases f i n with ⟨k,h⟩ | ⟨k,h⟩ | k
    · exact Or.inr (Or.inl ⟨by simpa using k,h⟩)
    · exact Or.inl ⟨Finset.mem_compl.mp k,h⟩
    · exact Or.inr (Or.inr k)
  · intro j z w
    obtain ⟨m,f⟩ := L.giveA j z w
    refine ⟨by simpa using m,?_⟩
    intro i n
    rcases f i n with ⟨k,h⟩ | ⟨k,h⟩ | k
    · exact Or.inr (Or.inl ⟨by simpa using k,h⟩)
    · exact Or.inl ⟨Finset.mem_compl.mp k,h⟩
    · exact Or.inr (Or.inr k)

theorem both (G Z : Finset ι) (d q : ℕ)
    (f : (Gᶜ \ Z).card ≤ x) (g : (G \ Z).card ≤ y)
    (fx : x ≤ Gᶜ.card) (gy : y ≤ G.card) :
    ∃ A B : Finset ι, A.card = x ∧ B.card = y ∧ Layout G Z A B d q := by
  obtain ⟨A,aa,af,ca⟩ := Finset.exists_subsuperset_card_eq Finset.sdiff_subset f fx
  obtain ⟨B,bb,bg,cb⟩ := Finset.exists_subsuperset_card_eq Finset.sdiff_subset g gy
  have cover (i : ι) (no : i ∉ Z) : (i ∉ G ∧ i ∈ A) ∨ (i ∈ G ∧ i ∈ B) := by
    by_cases m : i ∈ G
    · exact Or.inr ⟨m,bb (Finset.mem_sdiff.mpr ⟨m,no⟩)⟩
    · exact Or.inl ⟨m,aa (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr m,no⟩)⟩
  refine ⟨A,B,ca,cb,Finset.disjoint_left.mpr (fun _ h e =>
    (Finset.mem_compl.mp (af h)) (bg e)),?_,?_⟩
  · intro j _ h
    refine ⟨Finset.mem_compl.mp (af h),?_⟩
    intro i n
    exact (cover i n).imp_right Or.inl
  · intro j _ h
    refine ⟨bg h,?_⟩
    intro i n
    exact (cover i n).imp_right Or.inl

theorem short (G Z : Finset ι) (missing : x ≤ (Gᶜ \ Z).card)
    (gy : y ≤ G.card) (depth : d < q ∨ y ≤ (G \ Z).card) :
    ∃ A B : Finset ι, A.card = x ∧ B.card = y ∧ Layout G Z A B d q := by
  obtain ⟨A,_,sub,ca⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset _) (by simp) missing
  let R := (Finset.univ \ Z) \ A
  have inc : G \ Z ⊆ R := by
    intro i h
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,n⟩,
      fun t => (Finset.mem_compl.mp (Finset.mem_sdiff.mp (sub t)).1) m⟩
  have az (j : ι) (h : j ∈ Z) (mem : j ∈ A) : False := (Finset.mem_sdiff.mp (sub mem)).2 h
  by_cases le : y ≤ R.card
  · obtain ⟨B,_,subB,cb⟩ := Finset.exists_subsuperset_card_eq
      (Finset.empty_subset _) (by simp) le
    refine ⟨A,B,ca,cb,Finset.disjoint_left.mpr (fun _ h e =>
      (Finset.mem_sdiff.mp (subB e)).2 h),fun j z m => (az j z m).elim,?_⟩
    intro j z m
    exact ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (subB m)).1).2 z).elim
  have high : d < q := depth.resolve_right (fun l => le (l.trans (Finset.card_le_card inc)))
  have enough : y ≤ (R ∪ G).card :=
    gy.trans (Finset.card_le_card (Finset.subset_union_right))
  obtain ⟨B,all,subB,cb⟩ := Finset.exists_subsuperset_card_eq
    Finset.subset_union_left (le_of_not_ge le) enough
  refine ⟨A,B,ca,cb,?_,fun j z m => (az j z m).elim,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i h e
    rcases Finset.mem_union.mp (subB e) with r|g
    · exact (Finset.mem_sdiff.mp r).2 h
    · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp (sub h)).1) g
  · intro j z m
    have g : j ∈ G := by
      rcases Finset.mem_union.mp (subB m) with r|g
      · exact ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp r).1).2 z).elim
      · exact g
    refine ⟨g,?_⟩
    intro i n
    by_cases h : i ∈ A
    · exact Or.inl ⟨Finset.mem_compl.mp (Finset.mem_sdiff.mp (sub h)).1,h⟩
    exact Or.inr (Or.inr ⟨high,all (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,n⟩,h⟩)⟩)

theorem choose (G Z : Finset ι) (fx : x ≤ Gᶜ.card) (gy : y ≤ G.card)
    (dep : d < q ∨ ((Gᶜ \ Z).card ≤ x ∧ (G \ Z).card ≤ y)) :
    ∃ A B : Finset ι, A.card = x ∧ B.card = y ∧ Layout G Z A B d q := by
  by_cases a : (Gᶜ \ Z).card ≤ x
  · by_cases b : (G \ Z).card ≤ y
    · exact both G Z d q a b fx gy
    have h := dep.resolve_right (fun r => b r.2)
    obtain ⟨B,A,e,f,l⟩ := short Gᶜ Z (x := y) (by simpa using (le_of_not_ge b)) fx (Or.inl h)
    exact ⟨A,B,f,e,reverse l⟩
  have h := dep.resolve_right (fun r => a r.1)
  exact short G Z (le_of_not_ge a) gy (Or.inl h)

theorem balanced (H : Basis v a b c G Z d q) {s : Bundle}
    (fx : x ≤ Gᶜ.card) (gy : y ≤ G.card)
    (dep : d < q ∨ ((Gᶜ \ Z).card ≤ x ∧ (G \ Z).card ≤ y))
    (sa : q * Gᶜ.card + x = s a + d * (Z ∩ Gᶜ).card)
    (sb : q * G.card + y = s b + d * (Z ∩ G).card)
    (sc : Z.card = s c) : Solvable v s := by
  obtain ⟨A,B,ca,cb,l⟩ := choose G Z fx gy dep
  exact complete H l (by rw [ca,sa]) (by rw [cb,sb]) sc

end EFX.Last
