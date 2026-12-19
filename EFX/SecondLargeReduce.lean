import EFX.Phase
import EFX.SecondRepair
import EFX.IntegerCrossFinal
import EFX.IntegerCrossSmall
import EFX.FundedAdjusted
import EFX.PromoteBy

/-! A second crossing with more than one layer's worth of B remaining.
First clear the exact budget for the next layer. A deficit either reaches the
ready case or permits a positive block of promotions. The integral crossing
and repair leave only the strict negative deficit at the promoted endpoint. -/
noncomputable section
namespace EFX.Board.Phase
open Selection BidFirst BidFirst.Shifted
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d e u : ι}
variable (D : P.Phase q t h X i j r a p d α) (S : Selection.Second P q t h X r α l w b m)

include D in
theorem low_stock (limit : n ≤ q) (gu : u ∈ P.G) :
    (n:ℝ)*P.rho u ≤ (n:ℝ)-α + BidFirst.net P q t h X α u := by
  have e : (n:ℝ) ≤ q := by exact_mod_cast limit
  have le := mul_le_mul_of_nonneg_left (rhoG gu) (sub_nonneg.mpr e)
  linarith only [D.M.support.lowG gu,le]

include D S

theorem second_ell : ell q h α ≤ (b:ℝ)+m := by
  have le : ⌈h-((q:ℝ)-α)⌉₊+q ≤ ⌈h⌉₊+b+m := by
    by_cases nz : α = 0
    · rw [nz]
      have := base_max D.M.toEvent
      omega
    have := D.depth_bound nz
    have := S.pay
    omega
  have e : (⌈h-((q:ℝ)-α)⌉₊:ℝ)+q ≤ (⌈h⌉₊:ℝ)+b+m := by exact_mod_cast le
  unfold ell
  linarith only [e]

theorem second_gap (large : P.G.card < w) (no : ¬ Solvable P.v P.s) :
    (positiveG P q t h X α).card + P.bidD q t h (w-P.G.card) <
      b+1+m+(P.Gᶜ ∩ owners X).card := by
  have L := D.frame S
  have E := D.M.toEvent
  have g : 0 < P.G.card := Finset.card_pos.mpr ⟨i,E.inside⟩
  have cap := E.bidD_mono (show w-P.G.card ≤ w-1 by omega)
  rw [L.cut] at cap
  by_contra! room
  have T : AdjustedFunded P q t h X r α 0 0 l (w-P.G.card)
      (b+1+m+(P.Gᶜ ∩ owners X).card-P.bidD q t h (w-P.G.card)) :=
    ⟨by have := S.stock; omega, S.bound.down (by omega), by have := S.pay; omega⟩
  apply no
  refine T.solve E D.M.support D.round (by omega)
    (.inr (fun _ gu => D.low_stock (T.limit E) gu)) ?_
  intro s le
  obtain ⟨Y,G⟩ := makeLayer E D.M.support D.high s le
  exact ⟨Y,G.toAdjusted⟩

theorem second_large_by (large : P.G.card < w) (wide : 2 ≤ ⌈h+α-q⌉₊)
    (plain : ∀ {e : ι} {z : ℕ}, Selected P q t h X α b e z → b < z → z+m+P.s 2 < w →
      ((q:ℝ)+t < h ∨ ∀ u ∈ P.G, X u = some false → P.R u ≤ (⌈h+α-q⌉₊ : ℝ)) →
      ell q h α ≤ (b:ℝ)+m →
      (positiveG P q t h X α).card + P.bidD q t h (w-P.G.card) <
        b+1+m+(P.Gᶜ ∩ owners X).card → Solvable P.v P.s)
    (run : ∀ {e : ι} {z s : ℕ} (H : Last.Launch (D.frame S) e z s (promote P q h X α)),
      ((P.G \ H.T).card ≤ s + (P.Gᶜ ∩ owners X).card ∨
       H.D.fuel ≤ H.T.card + (P.Gᶜ ∩ owners X).card) → Solvable P.v P.s) :
    Solvable P.v P.s := by
  by_contra no
  have L := D.frame S
  obtain ⟨z,e,_,depth,sel,_,left⟩ := L.after no
  have gap := D.second_gap S large no
  by_cases ready : (q:ℝ)+t < h ∨
      ∀ u ∈ P.G, X u = some false → P.R u ≤ (⌈h+α-q⌉₊ : ℝ)
  · exact no (plain sel depth left ready (D.second_ell S) gap)
  push_neg at ready
  obtain ⟨bare,u,g,c,gt⟩ := ready
  have step : (promote P q h X α).Nonempty := by
    rw [promoted_eq]
    exact ⟨u,Finset.mem_filter.mpr ⟨g,c,lt_of_le_of_lt (Nat.le_ceil _) gt⟩⟩
  have sub : oldLower P X ⊆ positiveG P q t h X α := by
    intro v hv
    obtain ⟨gv,cv⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨gv,?_⟩
    rw [CrossG.height_low gv cv]
    exact Nat.ceil_pos.mpr (by linarith only [D.high])
  have lo := Finset.card_le_card sub
  by_cases hi : b+1+m+(P.Gᶜ ∩ owners X).card ≤ (promote P q h X α).card * ⌈h-((q:ℝ)-α)⌉₊ +
      P.bidD q t h (w-(promote P q h X α).card)
  · exact no (S.integer_cross D.M D.high bare step large (by omega) hi)
  have fail := lt_of_not_ge hi
  have bp := Finset.card_pos.mpr step
  have eq : h-((q:ℝ)-α) = h+α-q := by ring
  have paid : (promote P q h X α).card * ⌈h-((q:ℝ)-α)⌉₊ < (P.Gᶜ ∩ owners X).card := by
    rw [promoted_eq,eq] at fail ⊢
    rw [promoted_eq] at bp
    exact L.unfunded bp wide fail no
  exact no (after_failure_by L D.M D.high bare D.above D.choice
    (.inr (fun _ gu => D.low_stock L.width gu)) sel depth left bp (by rw [eq]; exact wide)
    paid (by omega) fail (fun _ H cover => run H cover))

end EFX.Board.Phase
