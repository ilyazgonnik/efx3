import EFX.FundedReadyData

/-! Preparing a terminal circulation. The depth at the shifted stock
either certifies a sufficient number of B returners, or limits the
remaining demand to the positions that can take a direct B. -/
noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w z m k l s n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {L : Frame P q t h X i j r a l w b m}
variable {U : Finset ι}

theorem plain_launch (L : Frame P q t h X i j r a l w b m)
    (sel : Selected P q t h X a b d z) (depth : b < z) (left : z+m+P.s 2 < w)
    (high : (q:ℝ)+1 ≤ h+a) (ready : (q:ℝ)+t < h ∨
      ∀ u ∈ P.G, X u = some false → P.R u ≤ (⌈h+a-q⌉₊ : ℝ))
    (ellBound : ell q h a ≤ (b:ℝ)+m) :
    Launch L d z m ∅ := by
  refine ⟨sel,depth,high,Finset.empty_subset _,?_,fun f => (Finset.not_nonempty_empty f).elim,
    left,by simp,L.S.more,fun f => (Finset.not_nonempty_empty f).elim,
    fun _ _ _ _ => ellBound⟩
  intro bare u g low _
  rw [P.rho_in g,show h-((q:ℝ)-a) = h+a-q by ring]
  exact ready.resolve_left (not_lt.mpr bare) u g low

theorem plain_room (H : Launch L d z s U)
    (paid : (positiveG P q t h X a \ U).card + P.bidD q t h (w-U.card-P.G.card) <
      b+1+s+(P.Gᶜ ∩ owners X).card) :
    (P.G \ H.T).card ≤ s + (P.Gᶜ ∩ owners X).card ∨
      H.D.fuel ≤ H.T.card + (P.Gᶜ ∩ owners X).card := by
  have reach : reaches P q t h b z :=
    ⟨d,H.sel.donor,by simpa [netF q t h X a H.sel.donor] using H.sel.meets⟩
  have hit : b ≤ P.bidD q t h z := by
    apply L.toEvent.bidD_ge.mpr
    rw [target]
    linarith only [L.toEvent.bidH_reaches.mp reach,Nat.le_ceil h]
  have sub : positiveG P q t h X a \ U ⊆ P.G :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have gs : (P.G \ H.T).card = P.G.card-H.T.card :=
    Finset.card_sdiff_of_subset (show H.T ⊆ P.G from Finset.sdiff_subset)
  have size : H.T.card = P.G.card-(positiveG P q t h X a \ U).card :=
    Finset.card_sdiff_of_subset sub
  change _ ∨ w-U.card-z-s ≤ H.T.card+(P.Gᶜ ∩ owners X).card
  rcases le_total (w-U.card-P.G.card) z with e|e
  · have := L.toEvent.bidD_inc e
    omega
  have := L.toEvent.bidD_mono e
  omega

end EFX.Board.Selection.Last