import EFX.ActiveCertificate
import EFX.CommonAward

/-! A single bonus per selected G base, including quantitative savings. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z n l : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Active
open Dense
variable {U : Finset ι} {k : ι}

theorem flag_sum {U G : Finset ι} (s : U ⊆ G) : ∑ k ∈ G, flag U k = U.card := by
  rw [← sum_flag U]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ ng => if_neg (fun m => ng (s m)))

theorem bonus_save (H : P.Book q t h X r) (one : 1 ≤ p)
    (sub : U ⊆ P.G) (high : (q : ℝ)+1 ≤ h) :
    Savings P q t h X U.card (P.bonusTag q t h X U p) := by
  let π := P.bonusTag q t h X U p
  let D := P.G \ owners X
  have lower (k : ι) (g : k ∈ P.G) :
      ⌈h - π k⌉₊ ≤ if k ∈ D then ⌈h-tag q t h X k⌉₊ else 0 := by
    have b : tag q t h X k ≤ π k := by
      have ng : k ∉ P.Gᶜ \ owners X := fun v => (Finset.mem_compl.mp (Finset.mem_sdiff.mp v).1) g
      unfold π
      rw [bonusTag,commonPrice,if_neg ng]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans one))
    by_cases c : k ∈ owners X
    · have hh : tag q t h X k = h := by rw [tag,Sweep.price,if_pos c]
      exact (Nat.ceil_eq_zero.mpr (sub_nonpos.mpr (hh.ge.trans b))).le.trans (Nat.zero_le _)
    rw [if_pos (show k ∈ D from Finset.mem_sdiff.mpr ⟨g,c⟩)]
    exact Nat.ceil_mono (sub_le_sub_left b h)
  have oldsum : (∑ k ∈ P.G, if k ∈ D then ⌈h-tag q t h X k⌉₊ else 0) = old P q t h X := by
    rw [← Finset.sum_filter]
    have e : P.G.filter (fun k => k ∈ D) = D := by ext; simp [D]
    rw [e]; rfl
  let A := P.G ∩ owners X
  let E := if (q : ℝ)+t < h then (∅ : Finset ι) else uppers X
  have eSub : E ⊆ P.G := by
    unfold E
    split
    · exact Finset.empty_subset _
    exact H.hit.extra.trans Finset.sdiff_subset
  have gain (k : ι) (g : k ∈ P.G) :
      ⌈h - π k⌉₊ + flag U k ≤ (if k ∈ D then ⌈h-tag q t h X k⌉₊ else 0)
        + flag A k + flag E k := by
    have oldle := lower k g
    by_cases ku : k ∈ U
    swap
    · rw [flag,if_neg ku]
      omega
    rw [show flag U k = 1 from if_pos ku]
    by_cases c : k ∈ owners X
    · rw [show flag A k = 1 from if_pos (Finset.mem_inter.mpr ⟨g,c⟩)]
      omega
    by_cases e : k ∈ E
    · rw [show flag E k = 1 from if_pos e]; omega
    have taglt : tag q t h X k < h := by
      rw [tag,Sweep.price,if_neg c]
      split
      · rename_i upper
        by_contra! expensive
        exact e (by simpa [E,not_lt.mpr expensive] using upper)
      linarith only [high]
    have ng : k ∉ P.Gᶜ \ owners X := fun v => (Finset.mem_compl.mp (Finset.mem_sdiff.mp v).1) g
    have room : 1 ≤ ⌈h-tag q t h X k⌉₊ := Nat.ceil_pos.mpr (sub_pos.mpr taglt)
    have cut : ⌈h - π k⌉₊ ≤ ⌈h-tag q t h X k⌉₊ - 1 := by
      apply Nat.ceil_le.mpr
      unfold π
      rw [bonusTag,commonPrice,if_neg ng,flag,if_pos ku,Nat.cast_one,
        Nat.cast_sub room,Nat.cast_one]
      linarith only [one,Nat.le_ceil (h-tag q t h X k)]
    rw [if_pos (show k ∈ D from Finset.mem_sdiff.mpr ⟨g,c⟩)]
    omega
  have sav := Finset.sum_le_sum gain
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    flag_sum sub,flag_sum eSub,flag_sum (show A ⊆ P.G from Finset.inter_subset_left),oldsum] at sav
  refine ⟨(Finset.sum_le_sum lower).trans_eq oldsum,?_,?_⟩
  · intro cheap
    simpa [E,cheap] using sav
  intro _
  apply le_trans sav
  apply Nat.add_le_add_left
  apply Finset.card_le_card
  unfold E
  split
  · exact Finset.empty_subset _
  exact Finset.Subset.refl _

theorem easy (H : P.Book q t h X r) (small : z ≤ P.G.card) (high : (q : ℝ)+1 ≤ h)
    (ok : t ≤ h-q ∨ (P.G.filter (fun k => h-q < P.R k)).card ≤ z) :
    ∃ B C π S, Certificate P q t h X z B C π S := by
  obtain ⟨U,p,c,sub,one,rich,poor,okU⟩ := P.bonus_pick small (by linarith only [high]) ok
  have M := H.bonus_menu sub one rich poor (okU.imp_right Or.inl)
  subst z
  refine ⟨_,_,_,_,M,rfl,?_,?_,?_,?_,bonus_save H one sub high⟩
  · rw [sum_on_G M,b_count H.choice]
    simp only [bonusB,commonBase,Finset.sum_add_distrib,← Finset.mul_sum,sum_flag]
  · intro k g nc
    have ng : k ∉ P.Gᶜ \ owners X := fun v => Finset.mem_compl.mp (Finset.mem_sdiff.mp v).1 g
    have prem := H.premium
    rw [bonusB,commonBase,bonusTag,commonPrice,if_neg ng,tag,Sweep.price,if_neg nc]
    rw [show flag (P.G \ owners X) k = 1 from if_pos (Finset.mem_sdiff.mpr ⟨g,nc⟩),Nat.mul_one]
    refine ⟨by omega,?_⟩
    rw [Nat.cast_add,Nat.cast_add]
    have tr := le_mul_of_one_le_right (Nat.cast_nonneg (flag U k) (α:=ℝ)) one
    by_cases e : k ∈ uppers X
    · rw [if_pos e,show flag (uppers X) k = 1 from if_pos e,Nat.cast_one]
      linarith only [prem,tr]
    rw [if_neg e,show flag (uppers X) k = 0 from if_neg e,Nat.cast_zero]
    linarith only [tr]
  · intro k c
    have ne : k ∉ uppers X := fun e => (Finset.mem_sdiff.mp (H.hit.extra e)).2 c
    have ng : k ∉ P.Gᶜ \ owners X := fun v => (Finset.mem_sdiff.mp v).2 c
    have n : k ∉ P.G \ owners X := fun v => (Finset.mem_sdiff.mp v).2 c
    by_cases u : k ∈ U <;> simp only [bonusB,commonBase,bonusTag,commonPrice,if_neg ng,flag,
      if_neg n,if_neg ne,tag,Sweep.price,if_pos c] <;> simp [u]
    linarith only [one]
  · exact fun _ _ => le_add_of_nonneg_right (le_max_left _ _)

end Active
end EFX.Board
