import EFX.PromoteLong
import EFX.TransferUpgrade
import EFX.FundedAdjusted
import EFX.ExcessShort
import EFX.LongFinish

/-! Post-promotion completion of a first crossing after the integer test
fails. The proof handles arbitrary numbers of promoted and surviving
ordinary G positions. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}


namespace Selection
variable {V : Finset ι}

theorem lower_cap (L : P.Ladder q t h X i j r a p d)
    (mode : α=0 ∨ α=a) (le : w ≤ r) :
    α=0 ∨ ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ (w:ℝ)-α + BidFirst.net P q t h X α u := by
  rcases mode with z|e
  · exact Or.inl z
  rw [e]
  right
  intro u g
  have bound := L.G g
  change (r:ℝ)*P.rho u ≤ p + BidFirst.net P q t h X a u at bound
  have inc := mul_le_mul_of_nonneg_left (rhoG g)
    (sub_nonneg.mpr (show (w:ℝ) ≤ r by exact_mod_cast le))
  linarith only [bound,inc,L.save]

theorem AdjustedTransfer.promoted
    (D : AdjustedTransfer P q t h X r a (V.card*⌈h-((q:ℝ)-a)⌉₊) V.card l w m)
    (M : Mode P q t h X i j r a)
    (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t) (above : (q:ℝ)<h)
    (choice : a=0 ∨ P.s 0 < P.originalCost q t h X)
    (round : ∀ u ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u)
    (low : a=0 ∨ ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ (w:ℝ)-a + BidFirst.net P q t h X a u)
    (sub : V ⊆ promote P q h X a) (bp : 0 < V.card)
    (small : V.card*⌈h-((q:ℝ)-a)⌉₊ < (P.Gᶜ ∩ owners X).card)
    (whole : w=0 ∨ V=promote P q h X a) :
    Solvable P.v P.s := by
  have E := M.toEvent
  have layers := upgrade E M.support high bare sub
  rcases le_or_gt (m+V.card) (positiveG P q t h X a).card with funded|gap
  · exact D.toAdjustedFunded.solve E M.support round funded low layers
  have room := Finset.card_le_card (sub.trans (promote_ready P q t h X a high))
  obtain ⟨y,b,H⟩ := Excess.choose E w
  rcases le_or_gt (w-y) m with short|long
  · exact Excess.short_adjusted M D gap room high round H short layers
  obtain ⟨Y,G,shape⟩ := upgrade_zero E M.support high bare sub room
  have eq := whole.resolve_left (by omega)
  subst V
  obtain ⟨J,O,ac,bc,cc⟩ := Excess.promoted_offer M D high bare above choice bp small gap H long G shape
  exact O.solve M ac bc cc

theorem Transfer.promoted (T : Transfer P q t h X r a l w m)
    (M : Mode P q t h X i j r a)
    (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t) (above : (q:ℝ)<h)
    (choice : a=0 ∨ P.s 0 < P.originalCost q t h X)
    (round : ∀ u ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u)
    (low : a=0 ∨ ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ (w:ℝ)-a + BidFirst.net P q t h X a u)
    (bp : 0 < (promote P q h X a).card)
    (fail : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w+P.G.card-(promote P q h X a).card) < m + P.bidD q t h w) :
    Solvable P.v P.s := by
  obtain ⟨V,b,sub,k,_,D,whole,small⟩ := T.adjust M.toEvent high fail
  have bound : a=0 ∨ ∀ u ∈ P.G, ((w-V.card:ℕ):ℝ)*P.rho u ≤
      ((w-V.card:ℕ):ℝ)-a + BidFirst.net P q t h X a u := by
    rcases low with z|cap
    · exact Or.inl z
    right
    intro u g
    have inc := mul_le_mul_of_nonneg_left (rhoG g)
      (sub_nonneg.mpr (show ((w-V.card:ℕ):ℝ) ≤ w by exact_mod_cast Nat.sub_le w V.card))
    linarith only [inc,cap u g]
  exact D.promoted M high bare above choice round bound sub
    (by have := T.pos; omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Finset.card_le_card sub)) small) whole

end Selection
end EFX.Board
