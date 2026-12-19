import EFX.Demand

namespace EFX.Sweep
open Dense
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {v : Values ι} {s : Bundle} {a b c : Good} {G Z U : Finset ι}
variable {q : ℕ} {t h : ℝ}

namespace Hit
variable (H : Hit v s a b c G Z U q t h)
include H

theorem countA : supply (lot G Z U a b c q) a = q * (Gᶜ \ Z).card := by
  unfold supply
  rw [← sum_flag,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : i ∈ Z <;> by_cases hg : i ∈ G <;>
    simp [lot,hz,hg,single,parcel,H.n.ac.symm,H.n.ab.symm,flag]

theorem stockB : supply (lot G Z U a b c q) b = s b := by
  unfold supply
  rw [H.countB,← sum_flag,← sum_flag,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : i ∈ Z
  · have hn : i ∉ U := fun hu => (Finset.mem_sdiff.mp (H.extra hu)).2 hz
    simp [lot,hz,single,H.n.bc.symm,flag,hn]
  by_cases hg : i ∈ G
  · simp [lot,hz,hg,parcel,flag]
  · have hn : i ∉ U := fun hu => hg (Finset.mem_sdiff.mp (H.extra hu)).1
    simp [lot,hz,hg,parcel,H.n.ab,flag,hn]

omit [Fintype ι] in
theorem units (i : ι) : lot G Z U a b c q i c = flag Z i := by
  by_cases hz : i ∈ Z <;> by_cases hg : i ∈ G <;>
    simp [lot,hz,hg,single,parcel,H.n.ac,H.n.bc,flag]

theorem stockC : supply (lot G Z U a b c q) c = s c := by
  simp only [supply,H.units,sum_flag,H.countC]

theorem high_stock [Nonempty ι] (ha : q * (Gᶜ \ Z).card ≤ s a) : Solvable v s := by
  let m := s a - q * (Gᶜ \ Z).card
  obtain ⟨Y,P,hy,hf,_,fixed⟩ := H.prices.fill H.nn H.fair m
  have hY : Complete s Y := by
    unfold Complete
    rw [hy]
    funext p
    rcases H.n.cover p with he|he|he
    · rw [he,Pi.add_apply,H.countA,parcel,if_pos rfl]
      exact Nat.add_sub_of_le ha
    · rw [he,Pi.add_apply,H.stockB]
      simp [parcel,H.n.ab]
    · rw [he,Pi.add_apply,H.stockC]
      simp [parcel,H.n.ac]
  have hc (i : ι) : Y i c = flag Z i := (fixed i c H.n.ac.symm).trans (H.units i)
  refine ⟨Y,hY,H.n.transfer hf (fun i => (wA (v := v) (a := a) (b := b) (c := c) i).symm) ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    rw [H.wB]
    exact le_max_right _ _
  · intro i hi
    rw [fixed i b H.n.ab.symm] at hi
    have hg : i ∈ G := by
      by_contra hn
      by_cases hz : i ∈ Z <;>
        simp [lot,hz,hn,single,parcel,H.n.bc.symm,H.n.ab] at hi
    rw [H.wB,big,max_eq_right (H.group i hg)]
  · intro i
    rw [hc]
    exact flag_le _ _
  · intro i hi
    rw [hc] at hi
    have hz : i ∈ Z := by by_contra hn; simp [flag,hn] at hi
    rw [H.wC,max_eq_right (H.wins i hz)]
  · intro i _
    rw [H.wC]
    exact le_max_right _ _

/-- Every attained integer demand can be completed at every stock of a,
including stocks that run out before the nominal price floor. -/
theorem solvable [Nonempty ι] (hsmall : s c < Fintype.card ι) : Solvable v s := by
  by_cases ha : q * (Gᶜ \ Z).card ≤ s a
  · exact H.high_stock ha
  have hb : s b ≤ (q+1) * (G \ Z).card := by
    rw [H.countB,Nat.succ_mul]
    exact Nat.add_le_add_left (Finset.card_le_card H.extra) _
  have hzz : Z.card < Fintype.card ι := by rw [← H.countC]; exact hsmall
  apply sparse_groups H.n H.pos H.group H.other H.countC.symm hzz H.winners _ hb
  rw [Nat.succ_mul]
  omega

end Hit

/-- Existence of a supported sweep point, with freely chosen orientation. -/
def Attained (v : Values ι) (s : Bundle) (c : Good) : Prop :=
  ∃ a b G Z U q t h, Hit v s a b c G Z U q t h

theorem Attained.solvable [Nonempty ι] (m : Attained v s c)
    (hsmall : s c < Fintype.card ι) : Solvable v s := by
  obtain ⟨_,_,_,_,_,_,_,_,H⟩ := m
  exact H.solvable hsmall

end EFX.Sweep
