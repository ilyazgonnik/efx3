import EFX.TransferComplete
import EFX.NarrowData

/-! Complete the initial sweep, low-A threshold, both stock tests at the
ladder, choice of the layer and all ordinary transfers. The two remaining
physical constructions enter here as explicit lemma arguments. -/
noncomputable section
namespace EFX
open Board
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem close_front
    (narrow : ∀ {P : Board ι} {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick}
        {i j : ι} {a p : ℝ} {d : ι} {L : P.Ladder q t h X i j r a p d} {n R : ℕ} {Z : Finset ι} {x : ℝ},
      P.Input Z x → Narrow.Base L n R → Solvable P.v P.s)
    (second : ∀ {P : Board ι} {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick}
        {i j : ι} {a p : ℝ} {d : ι} {α : ℝ} {l w b m : ℕ},
      P.Phase q t h X i j r a p d α → Selection.Second P q t h X r α l w b m →
      Solvable P.v P.s) : CloseFront ι := by
  intro P q t h X i j r a p d H left
  by_contra no
  rcases left with ⟨_,small⟩ | ⟨α,price,high,M,exits⟩
  · obtain ⟨_,_,I,_⟩ := H.input
    obtain ⟨_,_,D⟩ := Narrow.promote I H.tinted H.interior H.toLadder small H.last no
    exact no (narrow I D)
  have D := H.phase no M high price
  rcases exits with ⟨l,w,b,m,T⟩|⟨l,w,b,e,S⟩|⟨l,w,m,T,guard⟩
  · exact no (second D T)
  · exact no (S.solve M.toEvent M.support high D.round)
  exact no (D.transfer T guard)

omit [DecidableEq ι] in
/-- A statement with the actual sums, independent of all price notation.
The deleted coordinate in the right-hand side is measured by the observer. -/
theorem expand_efx (H : ThreeTypesWithZeros ι)
    (v : ι → Fin 3 → ℝ) (s : Fin 3 → ℕ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ X : ι → Fin 3 → ℕ, (∀ g, (∑ i, X i g) = s g) ∧
      ∀ i j g, 0 < X j g →
        (∑ f, (X j f : ℝ) * v i f) - v i g ≤ ∑ f, (X i f : ℝ) * v i f := by
  obtain ⟨X,complete,fair⟩ := H v s hv
  refine ⟨X,fun g => congrFun complete g,?_⟩
  intro i j g present
  exact sub_le_iff_le_add.mpr ((fair_iff v X).mp fair i j g present)

end EFX
