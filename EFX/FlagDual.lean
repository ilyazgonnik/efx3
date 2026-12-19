import EFX.FlagCore

noncomputable section
namespace EFX.Quota
variable {ι : Type} [DecidableEq ι]
variable {N S U W C O : Finset ι} {R D : ι → ℝ} {T p y : ℝ} {z : ℕ}

namespace Flags

/-- If a dual price has p < y, then all former C recipients have a flag.
At least one old upper is left unflagged. It bounds their bids by p, so
we may replace y by p without changing either selected set. -/
theorem repair_dual (H : Flags N S U R D T) (cap : z < N.card)
    (Q : Priced N R (fun i => R i - D i) W O p y)
    (cw : W.card + (N \ S).card = U.card + z) (co : O.card = (N \ S).card)
    (neg : p < y) : Priced N R (fun i => R i - D i) W O p p := by
  have sub : S ⊆ W := by
    intro i hi
    by_contra no
    have r := (low_neg Q H.rt neg (H.st hi) no).1
    linarith only [r,(H.high i hi).1]
  have miss : ¬ U ⊆ W := by
    intro u
    have l : U ⊆ W \ S := fun i hi =>
      Finset.mem_sdiff.mpr ⟨u hi,(Finset.mem_sdiff.mp (H.ut hi)).2⟩
    have c := Finset.card_le_card l
    rw [Finset.card_sdiff_of_subset sub] at c
    have b := Finset.card_le_card sub
    have := H.old_count
    omega
  obtain ⟨a,au,aw⟩ := Finset.not_subset.mp miss
  have tp : T ≤ p :=
    (H.upp a au).1.le.trans (le_trans (le_max_left _ _)
      (Q.lower a (H.old_top.sub au) aw))
  have eq : O = N \ S := by
    refine Finset.eq_of_subset_of_card_le ?_ co.ge
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨Q.accept.sub hi,?_⟩
    intro is
    have b := Q.accept.take i hi
    rw [cost,if_pos (sub is)] at b
    exact (not_le.mpr neg) (b.trans ((H.high i is).2.trans tp))
  have s (i) (ig : i ∈ N) (io : i ∉ O) : i ∈ S := by
    by_contra h
    exact io (eq.symm ▸ Finset.mem_sdiff.mpr ⟨ig,h⟩)
  have pp := H.tt.le.trans tp
  refine ⟨pp,Q.inside,⟨Q.accept.sub,?_,?_⟩,?_,?_⟩
  · intro i io
    apply le_trans _ (Q.accept.take i io)
    by_cases iw : i ∈ W
    · simpa only [cost,if_pos iw] using neg.le
    · simp [cost,iw]
  · intro i ig io
    have is := s i ig io
    rw [cost,if_pos (sub is)]
    exact (H.high i is).2.trans tp
  · intro i iw
    by_cases io : i ∈ O
    · exact (high_bid Q iw io).1.trans (le_max_left _ _)
    · have is := s i (Q.inside iw) io
      have l : 0 ≤ gain R (fun j => R j - D j) i :=
        sub_nonneg.mpr (max_le (H.rt i (Q.inside iw)).le
          (sub_le_self _ (H.high i is).1.le))
      exact le_trans (le_add_of_nonneg_left l) (le_max_right _ _)
  · intro i ig iw
    exact le_trans (max_le_max le_rfl (add_le_add le_rfl neg.le)) (Q.lower i ig iw)

variable [Fintype ι] [Nonempty ι]

theorem finish_dual (H : Flags N S U R D T) (cap : z < N.card)
    (extra : (N \ S).card ≤ U.card + z)
    (entry : Entry N R (fun i => R i - D i) (U.card + z - (N \ S).card) (N \ S).card) :
    FlagDual N S U R D z := by
  have room : U.card + z - (N \ S).card < N.card := by
    have := Finset.card_le_card H.ut
    omega
  obtain ⟨p,y,W,O,cw,co,Q⟩ := entry.prices room Finset.sdiff_subset rfl H.dual_eligible
  have count : W.card + (N \ S).card = U.card + z := by omega
  rcases le_or_gt y p with le|gt
  · exact ⟨W,O,p,y,Q,count,co,le⟩
  · exact ⟨W,O,p,p,H.repair_dual cap Q count co gt,count,co,le_rfl⟩

end Flags
end EFX.Quota
