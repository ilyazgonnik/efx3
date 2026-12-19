import EFX.TwoCases
import EFX.NarrowFinish
import EFX.IntegerCrossReady
import EFX.SecondLarge

/-! Complete EFX for arbitrary nonnegative additive valuations of three
types of goods. All auxiliary choices and all price inequalities are
discharged before instantiating the existence results below. -/

namespace EFX
variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem close_layers [DecidableEq ι] : CloseFront ι := by
  apply close_front
  · intros P q r t h X i j a p d L n R Z x I B
    exact Board.Narrow.finish I B
  · intros P q r t h X i j a p d α l w b m D T
    rcases le_or_gt w P.G.card with small|large
    · exact D.short_second T small
    · exact D.second_large T large D.wide

/-- Every stock of three types admits a complete EFX allocation.
This includes zero values and demands the deletion inequality even
when the deleted copy has zero value to the observer. -/
theorem three_types : ThreeTypesWithZeros ι := by
  classical
  exact front_iff.mpr close_layers

/-- The original two-surplus, one-scarce formulation. -/
theorem requested : Requested ι := by
  intro v s t positive _ _ _ _ _
  exact three_types v s (positive_nonnegative positive)

/-- Full statement without the problem-specific abbreviations. -/
theorem exists_complete_efx (v : ι → Fin 3 → ℝ) (s : Fin 3 → ℕ)
    (hv : ∀ i g, 0 ≤ v i g) :
    ∃ X : ι → Fin 3 → ℕ, (∀ g, (∑ i, X i g) = s g) ∧
      ∀ i j g, 0 < X j g →
        (∑ f, (X j f : ℝ) * v i f) - v i g ≤ ∑ f, (X i f : ℝ) * v i f :=
  expand_efx three_types v s hv

end EFX
