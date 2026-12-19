import EFX.DeepSupply

/-! The large-inventory branch. Either the effective depths coincide and
one final layer suffices, or the lower-density side chooses two neighboring
depths and the higher-density side pays for the initial seed. -/
noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι} {Z : Finset ι} {p : ℝ}

omit [Fintype ι] in
theorem stock_bound (Z D : Finset ι) {s d : ℕ} (le : (d+1)*(D \ Z).card ≤ s) :
    d*D.card + (D \ Z).card ≤ s + d*(Z ∩ D).card := by
  have eq := congrArg (fun x => d*x) (Finset.card_sdiff_add_card_inter D Z)
  dsimp only at eq
  rw [Nat.mul_add,Finset.inter_comm D Z] at eq
  rw [Nat.succ_mul] at le
  omega

omit [DecidableEq ι] in
theorem Strip.big_win (H : P.Strip Z) (i : ι) (hi : i ∈ Z) :
    (P.d : ℝ) * big P.v 0 1 i ≤ P.v i 2 := by
  have a := mul_le_mul_of_nonneg_right (H.wins i hi) (P.pos i 0).le
  rwa [mul_assoc,P.Rc,P.Kc] at a

omit [DecidableEq ι] in
theorem Strip.big_loss (H : P.Strip Z) (i : ι) (hi : i ∉ Z) :
    P.v i 2 ≤ ((P.d : ℝ)+1) * big P.v 0 1 i := by
  have a := mul_le_mul_of_nonneg_right (H.loses i hi) (P.pos i 0).le
  rwa [mul_assoc,P.Rc,P.Kc] at a

omit [DecidableEq ι] in
theorem Strip.basis (H : P.Strip Z) {q : ℕ} (d : P.d ≤ q) :
    Last.Basis P.v 0 1 2 P.G Z P.d q := by
  refine ⟨names_of_distinct (by decide) (by decide) (by decide),P.pos,P.depth,d,
    P.group,P.other,?_,?_⟩
  · exact H.big_win
  · exact H.big_loss


theorem Strip.oriented [Nonempty ι] (H : P.Strip Z)
    (ha : (P.d+1)*(P.Gᶜ \ Z).card ≤ P.s 0)
    (hb : (P.d+1)*(P.G \ Z).card ≤ P.s 1)
    (g : 0 < P.G.card) (dir : P.gStock Z * P.Gᶜ.card ≤ P.fStock Z * P.G.card) :
    Solvable P.v P.s := by
  let q := P.gStock Z / P.G.card
  let e := P.gStock Z % P.G.card
  have n : q * P.G.card + e = P.gStock Z := Nat.div_add_mod' _ _
  have low : e < P.G.card := Nat.mod_lt _ g
  have ab : P.d*P.Gᶜ.card + (P.Gᶜ \ Z).card ≤ P.fStock Z := stock_bound _ _ ha
  have bb : P.d*P.G.card + (P.G \ Z).card ≤ P.gStock Z := stock_bound _ _ hb
  have d : P.d ≤ q := (Nat.le_div_iff_mul_le g).mpr (by omega)
  have fit : q*P.Gᶜ.card ≤ P.fStock Z := by
    apply Nat.le_of_mul_le_mul_right _ g
    calc
      q * P.Gᶜ.card * P.G.card = (q * P.G.card) * P.Gᶜ.card := by ring
      _ ≤ P.gStock Z * P.Gᶜ.card := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := dir
  have cond : P.d < q ∨ (P.G \ Z).card ≤ e := by
    rcases d.eq_or_lt with eq|gt
    · rw [eq] at bb; omega
    · exact Or.inl gt
  by_cases enough : (q+1)*P.Gᶜ.card ≤ P.fStock Z
  · obtain ⟨_,_,_,_,_,plan⟩ := choose_depth H d enough n low cond
    exact plan.solvable
  let x := P.fStock Z - q*P.Gᶜ.card
  have balance : q*P.Gᶜ.card + x = P.fStock Z := Nat.add_sub_of_le fit
  rw [Nat.succ_mul] at enough
  have cap : x ≤ P.Gᶜ.card := by omega
  have room : P.d < q ∨ ((P.Gᶜ \ Z).card ≤ x ∧ (P.G \ Z).card ≤ e) := by
    rcases d.eq_or_lt with eq|gt
    · rw [eq] at ab bb; omega
    · exact Or.inl gt
  exact Last.balanced (H.basis d) cap low.le room balance n H.quota

def flip (P : Board ι) : Board ι where
  v i := P.v i ∘ labels 1 0 2
  s := P.s ∘ labels 1 0 2
  G := P.Gᶜ
  d := P.d
  pos := fun i _ => P.pos i _
  group := fun i hi => P.other i (Finset.mem_compl.mp hi)
  other := fun i hi => P.group i (by simpa using hi)
  depth := P.depth
  copies := P.copies
  small := P.small

theorem Strip.flip (H : P.Strip Z) : P.flip.Strip Z := by
  have eq (i : ι) : big P.flip.v 0 1 i = big P.v 0 1 i :=
    max_comm (P.v i 1) (P.v i 0)
  refine ⟨H.quota,?_,?_⟩
  · intro i hi
    apply le_of_mul_le_mul_right _ (P.flip.pos i 0)
    rw [mul_assoc,P.flip.Rc,P.flip.Kc,eq]
    exact H.big_win i hi
  · intro i hi
    apply le_of_mul_le_mul_right _ (P.flip.pos i 0)
    rw [mul_assoc,P.flip.Rc,P.flip.Kc,eq]
    exact H.big_loss i hi

theorem abundant [Nonempty ι] (H : P.Strip Z)
    (ha : (P.d+1)*(P.Gᶜ \ Z).card ≤ P.s 0)
    (hb : (P.d+1)*(P.G \ Z).card ≤ P.s 1)
    (f : 0 < P.Gᶜ.card) (g : 0 < P.G.card) : Solvable P.v P.s := by
  rcases le_total (P.gStock Z * P.Gᶜ.card) (P.fStock Z * P.G.card) with a|a
  · exact H.oriented ha hb g a
  have n : Names 1 0 2 := names_of_distinct (by decide) (by decide) (by decide)
  apply n.relabel_solution
  apply H.flip.oriented _ ha f
  · simpa [flip,fStock,gStock] using a
  · simpa [flip] using hb

omit [DecidableEq ι] in
theorem SectionAt.strip (H : P.SectionAt Z p) : P.Strip Z := by
  refine ⟨H.quota,?_,?_⟩
  · intro i hi
    exact (mul_le_mul_of_nonneg_right H.lower (zero_le_one.trans (P.one_R i))).trans (H.wins i hi)
  · intro i hi
    exact (H.loses i hi).trans
      (mul_le_mul_of_nonneg_right H.upper.le (zero_le_one.trans (P.one_R i)))

end EFX.Board

namespace EFX
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem deep_solved : CloseDeep ι := by
  intro P Z p H hb
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := H.orders
  have g : i ∈ P.G := Classical.byContradiction (fun n => (not_le.mpr hi) (P.other i n))
  have f : j ∈ P.Gᶜ := Finset.mem_compl.mpr (fun m => (not_le.mpr hj) (P.group j m))
  exact Board.abundant H.sectionAt.strip H.largeA.le hb
    (Finset.card_pos.mpr ⟨j,f⟩) (Finset.card_pos.mpr ⟨i,g⟩)

theorem events_iff : ThreeTypesWithZeros ι ↔ CloseEvents ι := by
  rw [after_cut_iff]
  exact ⟨And.left,fun h => ⟨h,deep_solved⟩⟩

theorem requested_of_events (events : CloseEvents ι) : Requested ι :=
  original_after_cut events deep_solved

end EFX
