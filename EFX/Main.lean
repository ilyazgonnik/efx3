import EFX.Frontier
import EFX.Finite

namespace EFX

/-- An exact finite obstruction to existence. The first three tests are
conditions on stocks, values and prices. The last test is a certified finite
search on the displayed input, with no oracle for the existence theorem. -/
def Counterexample (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∃ (z : ι → Good → ℤ) (s : Bundle) (a b c : Good) (G Z : Finset ι) (d : ℕ) (h : ℝ),
    Residual (integralRows z) s a b c G Z d h ∧
    Mixed (integralRows z) a b ∧
    Distinguishes (integralRows z) s ∧
    Finite.search z s Finset.univ.toList = none

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A reduction, not an assertion that there are no counterexamples. -/
theorem counterexample_iff :
    Counterexample ι ↔ ¬ ThreeTypesWithZeros ι := by
  classical
  have nd : (Finset.univ : Finset ι).toList.Nodup := Finset.nodup_toList _
  have cover : ∀ i : ι, i ∈ (Finset.univ : Finset ι).toList := by simp
  constructor
  · rintro ⟨z,s,a,b,c,G,Z,d,h,H,_,_,failure⟩ all
    exact (Finite.failure_iff nd cover).mp failure (all _ s (positive_nonnegative H.pos))
  · intro hn
    by_contra he
    apply hn
    apply frontier_suffices
    intro z s a b c G Z d h H hm hd
    by_contra bad
    exact he ⟨z,s,a,b,c,G,Z,d,h,H,hm,hd,(Finite.failure_iff nd cover).mpr bad⟩

/-- Equivalent formulation by absence of finite obstructions. -/
theorem target_iff_no_counterexample :
    ThreeTypesWithZeros ι ↔ ¬Counterexample ι := by
  classical
  rw [counterexample_iff,not_not]

/-- It suffices to rule out the finite obstructions also for the original question. -/
theorem original_of_no_counterexample (h : ¬Counterexample ι) : Requested ι :=
  requested_of_frontier (frontier_iff.mp (target_iff_no_counterexample.mpr h))

end EFX
