import EFX.Phase
import EFX.FundedEnd
import EFX.LongPlain
import EFX.PromoteFinish
import EFX.IntegerCrossFinal

/-! Complete the transfer after a first crossing, including the case
where there are fewer positive G heights than transfers. -/
noncomputable section
namespace EFX.Board.Phase
open Selection BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w m l : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d : ι}
variable (D : P.Phase q t h X i j r a p d α)
include D

theorem transfer_excess (T : Selection.Transfer P q t h X r α l w m)
    (gap : (positiveG P q t h X α).card < m) : Solvable P.v P.s := by
  obtain ⟨y,u,probe⟩ := Excess.choose D.M.toEvent w
  rcases le_or_gt (w-y) m with short|long
  · exact Excess.short_start D.M T gap D.high D.round probe short
  by_cases ready : (q:ℝ)+t < h ∨
      ∀ v ∈ P.G, X v = some false → P.rho v ≤ ⌈h-((q:ℝ)-α)⌉₊
  · exact Excess.long D.M T gap D.high D.round probe long ready (D.depth T)
  push_neg at ready
  obtain ⟨bare,v,g,low,strict⟩ := ready
  have step : (promote P q h X α).Nonempty :=
    ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨g,low⟩,
      lt_of_le_of_lt (Nat.le_ceil _) strict⟩⟩
  have sub : oldLower P X ⊆ positiveG P q t h X α := by
    intro b c
    obtain ⟨gb,lb⟩ := Finset.mem_filter.mp c
    exact Finset.mem_filter.mpr ⟨gb,Excess.lower_positive D.high gb lb⟩
  rcases le_or_gt (m + P.bidD q t h w) ((promote P q h X α).card * ⌈h-((q:ℝ)-α)⌉₊ +
      P.bidD q t h (w+P.G.card-(promote P q h X α).card)) with ok|fail
  · exact T.integer_cross D.M D.high bare step ((Finset.card_le_card sub).trans gap.le) ok
  exact T.promoted D.M D.high bare D.above D.choice D.round
    (lower_cap D.H.toLadder D.eq (by have := T.stock; omega)) (Finset.card_pos.mpr step) fail

theorem transfer (T : Selection.Transfer P q t h X r α l w m)
    (guard : target h (P.bidD q t h w) ≤ P.bidH q t h (w-1)) : Solvable P.v P.s := by
  rcases le_or_gt m (positiveG P q t h X α).card with room|gap
  · exact T.solve D.M.toEvent D.M.support D.high D.round room guard
  exact D.transfer_excess T gap

/-- The extra-unit repair permits a transfer even without the preceding-bid guard. -/
theorem transfer_any (T : Selection.Transfer P q t h X r α l w m) : Solvable P.v P.s := by
  rcases le_or_gt m (positiveG P q t h X α).card with room|gap
  · exact T.complete D.M.toEvent D.M.support D.high D.round room
      (lower_cap D.H.toLadder D.eq (by have := T.stock; omega))
  exact D.transfer_excess T gap

end EFX.Board.Phase
