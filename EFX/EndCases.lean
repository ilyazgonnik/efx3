import EFX.Stages

/-! Stock consequences at the two possible endpoints of the sweep. -/
noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)
variable {Z W : Finset ι} {p t M : ℝ} {X : ι → Jump.Pick}

structure SectionAt (Z : Finset ι) (p : ℝ) : Prop where
  quota : Z.card = P.s 2
  lower : (P.d : ℝ) ≤ p
  upper : p < (P.d : ℝ)+1
  wins : ∀ i ∈ Z, p * P.R i ≤ P.K i
  loses : ∀ i ∉ Z, P.K i ≤ p * P.R i

variable {P}
omit [DecidableEq ι] in
theorem SectionAt.reserve (H : P.SectionAt Z p) : P.reserve Z :=
  ⟨H.quota,fun i hi => (mul_le_mul_of_nonneg_right H.lower
    (zero_le_one.trans (P.one_R i))).trans (H.wins i hi)⟩

theorem ordinary_mono (quota : W.card = Z.card)
    (no : ∀ i ∈ W, i ∈ P.G → i ∉ Z → ∀ j ∈ Z, j ∉ P.G → j ∉ W → False) :
    (P.G \ Z).card ≤ (P.G \ W).card := by
  have h : (W ∩ P.G).card ≤ (Z ∩ P.G).card := by
    by_cases sub : W ∩ P.G ⊆ Z
    · exact Finset.card_le_card (fun _ hi => Finset.mem_inter.mpr
        ⟨sub hi,(Finset.mem_inter.mp hi).2⟩)
    obtain ⟨i,hi,iz⟩ := Finset.not_subset.mp sub
    obtain ⟨iw,ig⟩ := Finset.mem_inter.mp hi
    have step : Z \ P.G ⊆ W \ P.G := by
      intro j hj
      obtain ⟨jz,jg⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_sdiff.mpr ⟨Classical.byContradiction (no i iw ig iz j jz jg),jg⟩
    have x := Finset.card_le_card step
    have y := Finset.card_sdiff_add_card_inter W P.G
    have z := Finset.card_sdiff_add_card_inter Z P.G
    omega
  rw [Finset.inter_comm W,Finset.inter_comm Z] at h
  have a := Finset.card_sdiff_add_card_inter P.G W
  have b := Finset.card_sdiff_add_card_inter P.G Z
  omega

theorem Cut.count (H : P.SectionAt Z p) (D : P.Cut t X) :
    (P.G \ Z).card ≤ (P.G \ owners X).card := by
  apply ordinary_mono ((c_count X).symm.trans (D.quota.trans H.quota.symm))
  intro i iw ig iz j jz jg jw
  have xi := (mem_owners X i).mp iw
  have xj : X j ≠ none := fun e => jw ((mem_owners X j).mpr e)
  have base := D.order i xi ig j xj jg
  have jlow := H.wins j jz
  rw [P.outside jg,mul_one] at jlow
  have jhigh := P.score_loser (D.choice j) xj
  rw [P.score_out jg D.premium] at jhigh
  have pd : p = P.d := le_antisymm (jlow.trans jhigh) H.lower
  have loss := H.loses i iz
  rw [pd] at loss jlow
  unfold baseScore at base
  linarith only [loss,jlow,base]

theorem Cut.stock (H : P.SectionAt Z p) (D : P.Cut t X) :
    P.d * (P.G \ Z).card + (uppers X).card < P.s 1 := by
  have h := D.short
  rw [b_count D.choice] at h
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left P.d (D.count H)) _) h

theorem end_stock (H : P.SectionAt Z p) (_hm : P.ceiling M)
    (under : P.under (P.d+1) M) :
    (P.d+1) * (P.G \ Z).card < P.s 1 := by
  obtain ⟨Y,⟨c,prio,i,_,_,ok⟩,l⟩ := under
  have more : (P.G \ Z).card ≤ (P.G \ owners Y).card := by
    apply ordinary_mono ((c_count Y).symm.trans (c.trans H.quota.symm))
    intro a aw ag az j jz jg jw
    have ya := (mem_owners Y a).mp aw
    have yj : Y j ≠ none := fun e => jw ((mem_owners Y j).mpr e)
    have strict := prio a ya ag j yj jg
    have other := H.wins j jz
    rw [P.outside jg,mul_one] at other
    have bound := mul_le_mul_of_nonneg_right H.upper.le (sub_nonneg.mpr (P.one_R a))
    unfold baseScore at strict
    rw [Nat.cast_add,Nat.cast_one] at strict
    linarith only [bound,strict,other,H.loses a az]
  rw [b_count ok] at l
  exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ more).trans (Nat.le_add_right _ _)) l

theorem alternative [Nonempty ι] (H : P.SectionAt Z p) (stock : 0 < P.s 1) :
    Solvable P.v P.s ∨ P.jump ∨
    (P.d+1) * (P.G \ Z).card ≤ P.s 1 ∨
    ∃ t X, P.Cut t X ∧ P.d * (P.G \ Z).card + (uppers X).card < P.s 1 ∧
      P.s 1 < (P.d+1) * (P.G \ Z).card := by
  by_cases big : (P.d+1) * (P.G \ Z).card ≤ P.s 1
  · exact Or.inr (Or.inr (Or.inl big))
  rcases P.sweep H.reserve stock with sol | event | ⟨t,X,D⟩ | ⟨M,hm,low⟩
  · exact Or.inl sol
  · exact Or.inr (Or.inl event)
  · exact Or.inr (Or.inr (Or.inr ⟨t,X,D,D.stock H,lt_of_not_ge big⟩))
  · exact (big (end_stock H hm low).le).elim

end EFX.Board
