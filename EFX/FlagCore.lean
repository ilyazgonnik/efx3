import EFX.Trial

noncomputable section
namespace EFX.Quota
variable {ι : Type} [DecidableEq ι]
variable {N S U W C O : Finset ι} {R D : ι → ℝ} {T p y : ℝ} {z : ℕ}

structure Flags (N S U : Finset ι) (R D : ι → ℝ) (T : ℝ) : Prop where
  st : S ⊆ N
  ut : U ⊆ N \ S
  rt : ∀ i ∈ N, 0 < R i
  tt : 0 < T
  high : ∀ i ∈ S, 0 < D i ∧ R i - D i ≤ T
  low : ∀ i ∈ (N \ S) \ U, D i ≤ 0 ∧ R i ≤ T
  upp : ∀ i ∈ U, T < R i ∧ D i ≤ R i - T

def FlagPrimary (N S U : Finset ι) (R D : ι → ℝ) (z : ℕ) :=
  ∃ W C p y, Priced N R D W C p y ∧ W.card = U.card + z ∧ C.card = S.card ∧
    y ≤ p ∧ U.card ≤ (W \ C).card

def FlagDual (N S U : Finset ι) (R D : ι → ℝ) (z : ℕ) :=
  ∃ W O p y, Priced N R (fun i => R i - D i) W O p y ∧ W.card + (N \ S).card =
    U.card + z ∧ O.card = (N \ S).card ∧ y ≤ p

namespace Flags

theorem old_gain (H : Flags N S U R D T) (i : ι) (iu : i ∈ U) : T ≤ gain R D i := by
  obtain ⟨r,d⟩ := H.upp i iu
  exact le_sub_comm.mpr (max_le (sub_nonneg.mpr r.le) d)

theorem old_top (H : Flags N S U R D T) : Top N (gain R D) U := by
  refine ⟨fun _ h => (Finset.mem_sdiff.mp (H.ut h)).1,?_⟩
  intro i hi j jg jo
  apply le_trans _ (H.old_gain i hi)
  by_cases js : j ∈ S
  · obtain ⟨d,l⟩ := H.high j js
    rwa [gain,max_eq_right d.le]
  · obtain ⟨d,l⟩ := H.low j (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨jg,js⟩,jo⟩)
    rwa [gain,max_eq_left d,sub_zero]

theorem dual_eligible (H : Flags N S U R D T) (i : ι) (ih : i ∈ N \ S) :
    0 ≤ R i - D i := by
  by_cases iu : i ∈ U
  · linarith only [H.tt,(H.upp i iu).2]
  exact sub_nonneg.mpr ((H.low i (Finset.mem_sdiff.mpr ⟨ih,iu⟩)).1.trans
    (H.rt i (Finset.mem_sdiff.mp ih).1).le)

theorem old_count (H : Flags N S U R D T) :
    S.card + (N \ S).card = N.card := by
  rw [Finset.card_sdiff_of_subset H.st]
  have := Finset.card_le_card H.st
  omega

theorem new_count (Q : Priced N R D W C p y) (h : C.card = S.card) (st : S ⊆ N) :
    (N \ C).card = (N \ S).card := by
  rw [Finset.card_sdiff_of_subset Q.accept.sub,Finset.card_sdiff_of_subset st,h]

theorem low_neg (Q : Priced N R D W C p y) (rt : ∀ i ∈ N, 0 < R i) (neg : p < y)
    {i : ι} (ig : i ∈ N) (iw : i ∉ W) : R i < D i ∧ i ∈ C := by
  have b : R i - max 0 (D i) + y ≤ p := le_trans (le_max_right _ _) (Q.lower i ig iw)
  have d : R i < D i := by
    by_contra! le
    linarith only [b,neg,max_le (rt i ig).le le]
  refine ⟨d,?_⟩
  by_contra h
  have a := Q.accept.leave i ig h
  rw [cost,if_neg iw] at a
  linarith only [a,d,rt i ig]

theorem high_bid (Q : Priced N R D W C p y) {i : ι} (iw : i ∈ W) (ic : i ∈ C) :
    p ≤ R i ∧ y ≤ D i := by
  have a := Q.accept.take i ic
  rw [cost,if_pos iw] at a
  have b := Q.upper i iw
  have le : R i - max 0 (D i) + y ≤ R i := by
    linarith only [a,le_max_right 0 (D i)]
  rw [bid,gain,max_eq_left le] at b
  exact ⟨b,a⟩

/-- Negative ordinary price in the first quota forces all new ordinary
rows into W. The surcharge can thus be transferred to the dual quota. -/
theorem dual_entry (H : Flags N S U R D T) (Q : Priced N R D W C p y)
    (h : C.card = S.card) (neg : p < y) :
    (N \ S).card ≤ W.card ∧ Entry N R (fun i => R i - D i) (W.card - (N \ S).card)
      (N \ S).card := by
  let D' (i : ι) := R i - D i
  have diff : W \ C = N \ C := by
    ext i
    constructor
    · intro hi
      obtain ⟨iw,ic⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨Q.inside iw,ic⟩
    · intro hi
      obtain ⟨ig,ic⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr
        ⟨Classical.byContradiction fun iw => ic (low_neg Q H.rt neg ig iw).2,ic⟩
  have card := Finset.card_sdiff_add_card_inter W C
  rw [diff,new_count Q h H.st] at card
  have large (i) (hi : i ∈ W ∩ C) : p ≤ gain R D' i := by
    obtain ⟨iw,ic⟩ := Finset.mem_inter.mp hi
    obtain ⟨r,d⟩ := high_bid Q iw ic
    unfold gain D'
    exact le_sub_comm.mpr (max_le (sub_nonneg.mpr r) (sub_le_sub_left (neg.le.trans d) _))
  have small (i) (ig : i ∈ N) (iw : i ∉ W) : gain R D' i ≤ p :=
    le_trans (sub_le_self _ (le_max_left _ _))
      (le_trans (le_max_left _ _) (Q.lower i ig iw))
  obtain ⟨V,cv,sv,top⟩ := large_inside (gain R D') Q.inside
    (fun _ h => (Finset.mem_inter.mp h).1) large small
  have inc : positive N D' \ V ⊆ W \ V := by
    intro i hi
    obtain ⟨mem,nv⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨ig,pos⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_sdiff.mpr ⟨Classical.byContradiction
      (fun nw => (not_le.mpr pos) (sub_nonpos.mpr (low_neg Q H.rt neg ig nw).1.le)),nv⟩
  refine ⟨by omega,V,by omega,top,(Finset.card_le_card inc).trans ?_⟩
  rw [Finset.card_sdiff_of_subset sv]
  omega

end Flags
end EFX.Quota
