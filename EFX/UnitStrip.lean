import EFX.JumpMenu
import EFX.FinishDeep

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

def atDepth (P : Board ι) (q : ℕ) (d : 1 ≤ q) : Board ι := { P with d := q, depth := d }

namespace Book
variable (H : P.Book q t h X r)
include H

theorem strip (small : h ≤ (q : ℝ)+1) :
    (P.atDepth q H.depth).Strip (owners X) := by
  refine ⟨(c_count X).symm.trans H.copies,?_,?_⟩
  · intro a c
    have g := H.choice a
    rw [(mem_owners X a).mp c] at g
    have l := P.surplusB q t h a
    rw [title_eq g] at l
    change (q : ℝ) * P.R a ≤ P.K a
    linarith only [l,H.base_le]
  · intro a c
    change P.K a ≤ ((q : ℝ)+1)*P.R a
    have g := H.choice a
    have l := P.surplusC q t h a
    cases e : X a with
    | none => exact (c ((mem_owners X a).mpr e)).elim
    | some b =>
      rw [e] at g
      cases b
      · rw [lower_eq g] at l
        linarith only [l,small,P.one_R a]
      · rw [upper_eq g] at l
        linarith only [l,small,H.premium]

theorem current : (P.atDepth q H.depth).Book q t h X r :=
  ⟨le_rfl,H.premium,H.base_le,H.choice,H.copies,H.stock,H.depth,H.openF⟩

end Book

theorem Event.unit_large (E : P.Event q t h X i j r) (unit : h ≤ (q : ℝ)+1)
    (ha : (q+1)*(P.Gᶜ \ owners X).card ≤ P.s 0)
    (hb : (q+1)*(P.G \ owners X).card ≤ P.s 1) : Solvable P.v P.s := by
  letI : Nonempty ι := ⟨i⟩
  exact abundant (P := P.atDepth q E.book.depth) (E.book.strip unit) ha hb
    (Finset.card_pos.mpr ⟨j,Finset.mem_compl.mpr E.outside⟩)
    (Finset.card_pos.mpr ⟨i,E.inside⟩)

end EFX.Board
