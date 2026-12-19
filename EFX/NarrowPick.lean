import EFX.BidFirstQueue
import EFX.Ladder

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}
theorem pick (F : Finset ι) (ne : F.Nonempty) (v : ι → ι → ℝ) :
    ∃ p : Equiv.Perm ι, (∀ u ∉ F, p u = u) ∧ (∀ u, v u u ≤ v u (p u)) ∧
      (∀ i ∈ F, ∀ j ∈ F, v i (p i) < v i (p j) → v j (p i) ≤ v j (p j)) ∧
      ∃ b ∈ F, ∀ u ∈ F, v u (p b) ≤ v u (p u) := by
  classical
  let ok (p : ι → ι) :=
    Function.Bijective p ∧ (∀ u ∉ F, p u = u) ∧ (∀ u, v u u ≤ v u (p u))
  let good := Finset.univ.filter ok
  have goodID : id ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Function.bijective_id,fun _ _ => rfl,fun _ => le_rfl⟩
  let score (p : ι → ι) := ∑ u, v u (p u)
  obtain ⟨p,m,best⟩ := Finset.exists_max_image good score ⟨id,goodID⟩
  obtain ⟨_,bij,fix,weak⟩ := Finset.mem_filter.mp m
  let all := (Finset.univ : Finset ι).toList
  have cover (u : ι) : u ∈ all := Finset.mem_toList.mpr (Finset.mem_univ _)
  let edge (u b : ι) := u ∈ F ∧ (b ∈ F → v u (p u) < v u (p b))
  have ac : Crossing.Return.Acyclic edge := by
    intro a cycle
    obtain ⟨w,perm,step,b,strict⟩ := Crossing.Return.rotate_cycle all cover
      (Finset.nodup_toList _) cycle
    have onto : Function.Surjective w := by
      intro u
      obtain ⟨e,_,he⟩ := List.mem_map.mp (perm.mem_iff.mpr (cover u))
      exact ⟨e,he⟩
    have inj := Finite.injective_iff_surjective.mpr onto
    have stable (u : ι) (h : u ∉ F) : w u = u :=
      (step u).resolve_right (fun e => h e.1)
    have rises (u : ι) (h : edge u (w u)) : v u (p u) < v u (p (w u)) := by
      apply h.2
      by_contra out
      have eq : w u = u := inj (stable _ out)
      exact out (eq.symm ▸ h.1)
    have le (u : ι) : v u (p u) ≤ v u (p (w u)) := by
      rcases step u with e|e
      · rw [e]
      exact (rises u e).le
    have check : p ∘ w ∈ good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,bij.comp ⟨inj,onto⟩,?_,
        fun u => (weak u).trans (le u)⟩
      intro u out
      rw [Function.comp_apply,stable u out,fix u out]
    have inc : score p < score (p ∘ w) :=
      Finset.sum_lt_sum (fun u _ => le u) ⟨b,Finset.mem_univ _,rises b strict⟩
    exact inc.not_ge (best _ check)
  obtain ⟨a,ha⟩ := ne
  have live : 0 < all.length := by
    apply List.length_pos_iff.mpr
    intro e
    have hv := cover a
    simp [e] at hv
  obtain ⟨b,none⟩ := Crossing.Return.source ac cover live
  have inside : b ∈ F := by
    by_contra out
    exact none a ⟨ha,fun hb => (out hb).elim⟩
  refine ⟨Equiv.ofBijective p bij,fix,weak,?_,b,inside,
    fun u hu => le_of_not_gt (fun h => none u ⟨hu,fun _ => h⟩)⟩
  intro i im j jm low
  by_contra! high
  apply ac i
  exact Relation.TransGen.tail
    (Relation.TransGen.single (show edge i j from ⟨im,fun _ => low⟩)) ⟨jm,fun _ => high⟩

end EFX.Board.Narrow
