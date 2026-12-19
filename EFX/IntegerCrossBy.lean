import EFX.IntegerCrossShort
import EFX.PromoteBy
import EFX.Phase
import EFX.TintDiscount

noncomputable section
namespace EFX.Board.BidFirst.Shifted.Frame
open Dense Selection
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m l : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j : ι}

theorem small_case_by (L : Frame P q t h X i j r a l w b m)
    (M : Mode P q t h X i j r a)
    (high : (q:ℝ)+1 ≤ h+a) (wide : 2 ≤ ⌈h+a-q⌉₊)
    (reg : ∀ u ∈ P.G, P.shift q (h+a) u ≠ 0)
    (ne : ∀ u ∈ P.G, P.R u ≠ t+a)
    (above : (q:ℝ)<h)
    (choice : a=0 ∨ P.s 0 < P.originalCost q t h X)
    (low : a=0 ∨ ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ (w:ℝ)-a + BidFirst.net P q t h X a u)
    (small : w ≤ P.G.card)
    (run : ∀ e z s (H : Selection.Last.Launch L e z s (promote P q h X a)),
      ((P.G \ H.T).card ≤ s + (P.Gᶜ ∩ owners X).card ∨
       H.D.fuel ≤ H.T.card + (P.Gᶜ ∩ owners X).card) → Solvable P.v P.s) : Solvable P.v P.s := by
  by_contra no
  obtain ⟨bare,pos,paid,scarce,fail⟩ := L.short_failure M high wide reg ne small no
  obtain ⟨_,_,_,depth,sel,_,left⟩ := L.after no
  rw [show h+a-q = h-((q:ℝ)-a) by ring] at wide
  exact no (Selection.after_failure_by L M high bare above choice low sel depth left pos
    wide paid (fun _ => scarce) fail (run _ _))

end EFX.Board.BidFirst.Shifted.Frame

namespace EFX.Board.Phase
open Selection
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m l : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d : ι}

theorem short_second_by (D : P.Phase q t h X i j r a p d α)
    (T : Selection.Second P q t h X r α l w b m) (small : w ≤ P.G.card)
    (run : ∀ e z s (H : Selection.Last.Launch (D.frame T) e z s (promote P q h X α)),
      ((P.G \ H.T).card ≤ s + (P.Gᶜ ∩ owners X).card ∨
       H.D.fuel ≤ H.T.card + (P.Gᶜ ∩ owners X).card) → Solvable P.v P.s) : Solvable P.v P.s := by
  have both : (∀ u ∈ P.G, P.shift q (h+α) u ≠ 0) ∧ (∀ u ∈ P.G, P.R u ≠ t+α) := by
    rcases D.eq with z|e
    · rw [z,add_zero,add_zero]
      have R := D.M.toEvent.regular D.H.tinted
      exact ⟨R.separated,R.distinct⟩
    rw [e]
    exact D.H.toLadder.shift_regular D.H.peak D.H.grid
  exact (D.frame T).small_case_by D.M D.high D.wide both.1 both.2 D.above D.choice
    (Selection.lower_cap D.H.toLadder D.eq (by have := T.stock; omega)) small run

end EFX.Board.Phase
