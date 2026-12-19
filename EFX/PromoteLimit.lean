import EFX.PromoteLaunch
import EFX.PromoteRecover

/-! A launch lacking enough terminal positions can instead be funded
by the G layer. The same stock test applies to the shorter first bid. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e k saved : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {V : Finset ι}

namespace After

theorem launch_room (L : Frame P q t h X i j r a l w b m)
    (M : Mode P q t h X i j r a)
    (H : Last.Launch L d z n (promote P q h X a))
    (bare : h ≤ q+t) (above : (q:ℝ)<h)
    (choice : a=0 ∨ P.s 0 < P.originalCost q t h X)
    (low : a=0 ∨ ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ (w:ℝ)-a + BidFirst.net P q t h X a u)
    (bp : 0 < (promote P q h X a).card) (paid : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ < (P.Gᶜ ∩ owners X).card)
    (small : w ≤ P.G.card → w < b+1+m+(P.G ∩ owners X).card+(uppers X).card)
    (fail : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ + P.bidD q t h (w-(promote P q h X a).card) < b+1+m+(P.Gᶜ ∩ owners X).card)
    (no : ¬Solvable P.v P.s) :
    (P.G \ H.T).card ≤ n + (P.Gᶜ ∩ owners X).card ∨ H.D.fuel ≤ H.T.card + (P.Gᶜ ∩ owners X).card := by
  have E := M.toEvent
  let B := positiveG P q t h X a
  let V := promote P q h X a
  have sub : V ⊆ B := promote_ready P q t h X a H.high
  have bg : B ⊆ P.G := Finset.filter_subset _ _
  have rest : B \ V ⊆ P.G := Finset.sdiff_subset.trans bg
  have ts : H.T.card = P.G.card - (B.card-V.card) := by
    change (P.G \ (B \ V)).card = _
    rw [Finset.card_sdiff_of_subset rest,Finset.card_sdiff_of_subset sub]
  have gs : (P.G \ H.T).card = P.G.card-H.T.card :=
    Finset.card_sdiff_of_subset (show H.T ⊆ P.G from Finset.sdiff_subset)
  have big : B.card + (uppers X).card + (P.G ∩ owners X).card = P.G.card := positive_parts E H.high bare
  have ineq : V.card ≤ B.card := Finset.card_le_card sub
  have num := partsC E
  have save := H.save
  have dep := H.depth
  have win : reaches P q t h b z :=
    ⟨d,H.sel.donor,by simpa [netF q t h X a H.sel.donor] using H.sel.meets⟩
  have hit : b ≤ P.bidD q t h z := by
    apply E.bidD_ge.mpr
    rw [target]
    linarith only [E.bidH_reaches.mp win,Nat.le_ceil h]
  change (P.G \ H.T).card ≤ n + (P.Gᶜ ∩ owners X).card ∨ w-V.card-z-n ≤ H.T.card+(P.Gᶜ ∩ owners X).card
  by_contra! bad
  unfold V B at *
  apply no
  refine recover L M H.high bare above choice low bp paid small fail (by omega) ?_
  exact Or.inr ⟨z,n+1,by omega,by omega,Or.inr (by omega)⟩

end After
end EFX.Board.Selection
