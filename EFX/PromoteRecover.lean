import EFX.SelectionShift
import EFX.PromoteFinish
import EFX.PromoteAlgebra
import EFX.PromoteCounts

/-! Return to the funded and excess constructions after a failed
replacement capacity test at the second crossing. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e k saved : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {V : Finset ι}


namespace After


theorem recover (L : Frame P q t h X i j r a l w b m)
    (M : Mode P q t h X i j r a)
    (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t) (above : (q:ℝ)<h)
    (choice : a=0 ∨ P.s 0 < P.originalCost q t h X)
    (low : a=0 ∨ ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ (w:ℝ)-a + BidFirst.net P q t h X a u)
    (bp : 0 < (promote P q h X a).card) (paid : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ < (P.Gᶜ ∩ owners X).card)
    (small : w ≤ P.G.card → w < b+1+m+(P.G ∩ owners X).card+(uppers X).card)
    (fail : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ + P.bidD q t h (w-(promote P q h X a).card) < b+1+m+(P.Gᶜ ∩ owners X).card)
    (over : b+1+m+P.s 2+(uppers X).card+2*(promote P q h X a).card < w+(promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊)
    (alt : b+1+m ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ ∨
      ∃ y c, b+1+m ≤ P.bidD q t h y + (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ + c ∧
      y+c+P.s 2+(uppers X).card+2*(promote P q h X a).card ≤ w ∧
      (c=0 ∨ c+(P.Gᶜ ∩ owners X).card+(promote P q h X a).card ≤ (positiveG P q t h X a).card)) :
    Solvable P.v P.s := by
  have E := M.toEvent
  rw [← partsC E] at over alt
  simp only [← Nat.add_assoc] at over alt
  obtain ⟨v,R,p,vp,vt,stock,pay,cases⟩ := After.split (P.bidD q t h)
    (fun le => E.bidD_mono le) (fun le => E.bidD_inc le)
    (positive_parts E high bare) (Finset.card_le_card (promote_ready P q t h X a high))
    paid bp small fail over alt
  obtain ⟨V,sub,kv⟩ := Finset.exists_subset_card_eq vt
  have cnt := L.S.stock
  have A : AdjustedFunded P q t h X r a (V.card*⌈h-((q:ℝ)-a)⌉₊) V.card l R p := by
    refine ⟨by omega,M.middle_control (by omega),?_⟩
    rw [kv]
    have := L.S.pay
    omega
  have cmp : a=0 ∨ ∀ u ∈ P.G, (R:ℝ)*P.rho u ≤ (R:ℝ)-a + BidFirst.net P q t h X a u := by
    rcases low with zero|cap
    · exact Or.inl zero
    right
    intro u g
    have inc := mul_le_mul_of_nonneg_left (rhoG g)
      (sub_nonneg.mpr (show (R:ℝ) ≤ w by exact_mod_cast (show R ≤ w by omega)))
    linarith only [cap u g,inc]
  have layers := upgrade E M.support high bare sub
  rcases le_or_gt (p+V.card) (positiveG P q t h X a).card with ok|gap
  · exact A.solve E M.support L.reserve ok cmp layers
  rcases cases with cheap|⟨cap,all⟩|⟨zero,loose⟩
  · omega
  · have eq : V = promote P q h X a := Finset.eq_of_subset_of_card_le sub (by omega)
    exact AdjustedTransfer.promoted ⟨A,cap⟩ M high bare above choice L.reserve cmp
      sub (by omega) (by rw [eq]; exact paid) (Or.inr eq)
  obtain ⟨y,d,H⟩ := Excess.choose E R
  exact Excess.short_funded M A (by omega) gap
    (Finset.card_le_card (sub.trans (promote_ready P q t h X a high))) high L.reserve H
    (by rw [zero]; simp) layers

end After
end EFX.Board.Selection
