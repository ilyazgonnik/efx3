import EFX.FundedReadyData
import EFX.PromoteSlots

/-! A positive number of surviving low F positions after promotion
allows the same terminal circulation from the shorter second crossing. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e k saved : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {V : Finset ι}

namespace After


theorem launch (L : Frame P q t h X i j r a l w b m)
    (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t)
    (sel : Selected P q t h X a b d z) (depth : b < z) (left : z+m+P.s 2 < w)
    (bp : 0 < (promote P q h X a).card) (paid : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ < (P.Gᶜ ∩ owners X).card) (remain : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ < m) :
    Last.Launch L d z (m-(promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊) (promote P q h X a) := by
  refine ⟨sel,depth,high,Finset.Subset.refl _,?_,fun _ => bare,left,
    Nat.sub_add_cancel remain.le,Nat.sub_pos_of_lt remain,fun _ => paid,?_⟩
  · intro _ v g low ne
    exact Excess.keep_ready (Finset.mem_sdiff.mpr ⟨(CrossG.low_iff g).mpr low,ne⟩)
  intro v _ _ _
  have dv : ⌈h-((q:ℝ)-a)⌉₊ ≤ m := (Nat.le_mul_of_pos_left _ bp).trans remain.le
  have dd : (⌈h-((q:ℝ)-a)⌉₊:ℝ) ≤ m := by exact_mod_cast dv
  have rel : (q:ℝ) ≤ (⌈h⌉₊:ℝ) := L.toEvent.book.base_le.trans (Nat.le_ceil h)
  unfold ell
  linarith only [dd,rel,Nat.cast_nonneg b (α := ℝ)]

end After
end EFX.Board.Selection
