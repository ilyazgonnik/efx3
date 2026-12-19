import EFX.PromotePrice
import EFX.SecondCounts
import EFX.UnitCase

/-! Exact population counts and the A inventory at a nonpositive
post-promotion deficit. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e k saved : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {V : Finset ι}

theorem positive_parts (E : P.Event q t h X i j r)
    (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t) :
    (positiveG P q t h X a).card + (uppers X).card +
      (P.G ∩ owners X).card = P.G.card := by
  have fit : positiveG P q t h X a ∪ uppers X = P.G \ owners X := by
    ext u
    have c := E.choice u
    cases e : X u with
    | none => simp [positiveG,height,e]
    | some k =>
      cases k
      · have small : 0 < ⌈h-((q:ℝ)-a)⌉₊ := Nat.ceil_pos.mpr (by linarith only [high])
        by_cases g : u ∈ P.G <;> simp [positiveG,height,rate,e,g,small]
      rw [e] at c
      have g : u ∈ P.G := c.2.2
      simp [g,e]
  have dis : Disjoint (positiveG P q t h X a) (uppers X) := by
    apply Finset.disjoint_left.mpr
    intro u pos upp
    have l := positive_low bare pos
    simp [l] at upp
  rw [← Finset.card_union_of_disjoint dis,fit,Finset.card_sdiff_add_card_inter]

theorem partsC (E : P.Event q t h X i j r) :
    (P.Gᶜ ∩ owners X).card + (P.G ∩ owners X).card = P.s 2 := by
  have eq : P.Gᶜ ∩ owners X = owners X \ P.G := by ext; simp [and_comm]
  rw [eq,Finset.inter_comm P.G,Finset.card_sdiff_add_card_inter,← c_count,E.copies]

theorem replacement_width (E : P.Event q t h X i j r)
    (above : (q:ℝ)<h) (no : ¬Solvable P.v P.s)
    (budget : BidFirst.cost P q t h X a ≤ P.s 0+
      (promote P q h X a).card*⌈h-((q:ℝ)-a)⌉₊) : (q:ℝ)+1<h := by
  apply lt_of_not_ge
  intro small
  apply no
  apply E.unit_left small
  have count : q+1 ≤ ⌈h⌉₊ := show q < ⌈h⌉₊ by exact_mod_cast above.trans_le (Nat.le_ceil h)
  have heights : (promote P q h X a).card*⌈h-((q:ℝ)-a)⌉₊ ≤
      ∑ u, BidFirst.height P q t h X a u := by
    have sum : (∑ u ∈ promote P q h X a, BidFirst.height P q t h X a u) =
        (promote P q h X a).card*⌈h-((q:ℝ)-a)⌉₊ := by
      rw [← smul_eq_mul,← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro v mem
      obtain ⟨g,low⟩ := Finset.mem_filter.mp (promote_sub _ _ _ _ _ mem)
      exact CrossG.height_low g low
    rw [← sum]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Nat.mul_comm]
  unfold BidFirst.cost at budget
  exact (Nat.mul_le_mul_left _ count).trans (by omega)

end EFX.Board.Selection
