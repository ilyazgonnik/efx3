import EFX.FlagCore

noncomputable section
namespace EFX.Quota
variable {ι : Type} [DecidableEq ι]
variable {N S U W C O : Finset ι} {R D : ι → ℝ} {T p y : ℝ} {z : ℕ}

def FlagStrong (N S U : Finset ι) (R D : ι → ℝ) (T : ℝ) (z : ℕ) :=
  ∃ W C p y, Priced N R D W C p y ∧ W.card = U.card + z ∧ C.card = S.card ∧
    y ≤ p ∧ U.card ≤ (W \ C).card ∧ p-y ≤ T

namespace Flags

theorem primary_count (H : Flags N S U R D T) (Q : Priced N R D W C p y)
    (cc : C.card = S.card) (afford : p-y ≤ T) :
    U.card ≤ (W \ C).card := by
  have sub : (N \ C) \ W ⊆ (N \ S) \ U := by
    intro i hi
    obtain ⟨oc,iw⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨ig,ic⟩ := Finset.mem_sdiff.mp oc
    have d := Q.accept.leave i ig ic
    rw [cost,if_neg iw] at d
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ig,
      fun is => (not_lt.mpr d) (H.high i is).1⟩,?_⟩
    intro iu
    have b : R i - max 0 (D i) + y ≤ p :=
      le_trans (le_max_right _ _) (Q.lower i ig iw)
    rw [max_eq_left d] at b
    linarith only [b,afford,(H.upp i iu).1]
  have eq : (N \ C) ∩ W = W \ C := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨Q.inside h.1,h.2⟩,h.1⟩⟩
  have card := Finset.card_sdiff_add_card_inter (N \ C) W
  rw [eq,new_count Q cc H.st] at card
  have c := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset H.ut] at c
  have := Finset.card_le_card H.ut
  omega

omit [DecidableEq ι] in
theorem refine_price {B : Finset ι} (sub : B ⊆ S) (bound : z ≤ B.card)
    (up : ∀ i ∈ B, p ≤ R i) (lo : ∀ i ∈ S, i ∉ B → R i ≤ p) :
    ∃ V : Finset ι, ∃ a : ℝ, V ⊆ S ∧ V.card = z ∧ p ≤ a ∧
      (∀ i ∈ V, a ≤ R i) ∧ (∀ i ∈ S, i ∉ V → R i ≤ a) := by
  classical
  rcases bound.eq_or_lt with e|l
  · exact ⟨B,p,sub,e.symm,le_rfl,up,lo⟩
  obtain ⟨V,cv,top⟩ := choose B R bound
  obtain ⟨a,hi,below⟩ := top.price (cv.trans_lt l)
  obtain ⟨j,jb,jv⟩ := Finset.not_subset.mp
    (show ¬ B ⊆ V from fun h => (not_le.mpr (cv.trans_lt l)) (Finset.card_le_card h))
  have pa := (up j jb).trans (below j jb jv)
  refine ⟨V,a,fun _ h => sub (top.sub h),cv,pa,hi,?_⟩
  intro i is' iv
  by_cases ib : i ∈ B
  · exact below i ib iv
  · exact (lo i is' ib).trans pa

theorem primary_expensive (H : Flags N S U R D T) (Q : Priced N R D W C p y)
    (cw : W.card = U.card + z) (cc : C.card = S.card) (costly : T < p-y) :
    FlagStrong N S U R D T z := by
  have eq : S = C := by
    refine Finset.eq_of_subset_of_card_le ?_ cc.le
    intro i is'
    by_contra ic
    obtain ⟨d,l⟩ := H.high i is'
    have b := Q.accept.leave i (H.st is') ic
    by_cases iw : i ∈ W
    · rw [cost,if_pos iw] at b
      have g := Q.upper i iw
      rw [bid,gain,max_eq_right d.le] at g
      have le : max (R i) (R i - D i + y) ≤ T+y :=
        max_le (by linarith only [l,b]) (by linarith only [l])
      linarith only [le,g,costly]
    · rw [cost,if_neg iw] at b
      exact (not_lt.mpr b) d
  subst C
  have sub : W \ S ⊆ U := by
    intro i hi
    obtain ⟨iw,is'⟩ := Finset.mem_sdiff.mp hi
    by_contra iu
    obtain ⟨d,l⟩ := H.low i
      (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Q.inside iw,is'⟩,iu⟩)
    have g := Q.upper i iw
    rw [bid,gain,max_eq_left d] at g
    have le : max (R i) (R i - 0 + y) ≤ T+y :=
      max_le (by linarith only [l,Q.sign]) (by linarith only [l])
    linarith only [le,g,costly]
  have bound : z ≤ (W ∩ S).card := by
    have := Finset.card_sdiff_add_card_inter W S
    have := Finset.card_le_card sub
    omega
  have up (i) (hi : i ∈ W ∩ S) : p ≤ R i := by
    obtain ⟨iw,is'⟩ := Finset.mem_inter.mp hi
    exact (high_bid Q iw is').1
  have lo (i) (hi : i ∈ S) (no : i ∉ W ∩ S) : R i ≤ p :=
    le_trans (le_max_left _ _) (Q.lower i (H.st hi)
      (fun iw => no (Finset.mem_inter.mpr ⟨iw,hi⟩)))
  obtain ⟨V,a,vs,cv,pa,hi,below⟩ := refine_price Finset.inter_subset_right bound up lo
  have disj : Disjoint U V :=
    Finset.disjoint_left.mpr fun _ iu iv => (Finset.mem_sdiff.mp (H.ut iu)).2 (vs iv)
  have us (i : ι) (ih : i ∈ S) (iv : i ∈ U ∪ V) : i ∈ V := by
    rcases Finset.mem_union.mp iv with u|v
    · exact ((Finset.mem_sdiff.mp (H.ut u)).2 ih).elim
    · exact v
  have price : 0 ≤ a-T := by linarith only [pa,costly,Q.sign]
  refine ⟨U ∪ V,S,a,a-T,?_,by rw [Finset.card_union_of_disjoint disj,cv],rfl,
    sub_le_self _ H.tt.le,Finset.card_le_card ?_,by linarith⟩
  · refine ⟨price,?_,⟨H.st,?_,?_⟩,?_,?_⟩
    · intro i ih
      rcases Finset.mem_union.mp ih with u|v
      · exact H.old_top.sub u
      · exact H.st (vs v)
    · intro i ih
      by_cases iv : i ∈ U ∪ V
      · rw [cost,if_pos iv]
        linarith only [hi i (us i ih iv),(H.high i ih).2]
      · rw [cost,if_neg iv]
        exact (H.high i ih).1.le
    · intro i ig is'
      by_cases iv : i ∈ U ∪ V
      · rw [cost,if_pos iv]
        have b := Q.accept.leave i ig is'
        have by' : cost W y i ≤ y := by
          by_cases iw : i ∈ W
          · simp [cost,iw]
          · simpa only [cost,if_neg iw] using Q.sign
        linarith only [b,by',costly,pa]
      · rw [cost,if_neg iv]
        exact (H.low i (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ig,is'⟩,
          fun iu => iv (Finset.mem_union_left _ iu)⟩)).1
    · intro i ih
      rcases Finset.mem_union.mp ih with u|v
      · apply le_trans _ (le_max_right _ _)
        linarith only [H.old_gain i u]
      · exact (hi i v).trans (le_max_left _ _)
    · intro i ig io
      have nu : i ∉ U := fun h => io (Finset.mem_union_left _ h)
      have g : gain R D i ≤ T := by
        by_cases is' : i ∈ S
        · obtain ⟨d,l⟩ := H.high i is'
          rwa [gain,max_eq_right d.le]
        · obtain ⟨d,l⟩ := H.low i
            (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ig,is'⟩,nu⟩)
          rwa [gain,max_eq_left d,sub_zero]
      refine max_le ?_ (by linarith only [g])
      by_cases is' : i ∈ S
      · exact below i is' (fun h => io (Finset.mem_union_right _ h))
      · exact (H.low i (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨ig,is'⟩,nu⟩)).2.trans (sub_nonneg.mp price)
  · intro i iu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ iu,(Finset.mem_sdiff.mp (H.ut iu)).2⟩

end Flags
end EFX.Quota
