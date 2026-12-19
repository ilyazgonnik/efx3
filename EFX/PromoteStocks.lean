import EFX.PromoteData
import EFX.IntegerCrossG

/-! Simultaneous promotions after the failed integer crossing. Promoting
min(w,|T|) positions handles both the last full layer and the case with
a positive residual bid. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}

namespace Selection

omit [DecidableEq ι] in
theorem promote_sub (P : Board ι) (q : ℕ) (h : ℝ) (X : ι → Jump.Pick) (a : ℝ) :
    promote P q h X a ⊆ oldLower P X := Finset.filter_subset _ _

omit [DecidableEq ι] in
theorem oldLower_sub (P : Board ι) (X : ι → Jump.Pick) : oldLower P X ⊆ P.G :=
  Finset.filter_subset _ _

theorem promote_ready (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (high : (q:ℝ)+1 ≤ h+a) :
    promote P q h X a ⊆ positiveG P q t h X a := by
  intro v e
  have low := Finset.mem_filter.mp (promote_sub _ _ _ _ _ e)
  exact Finset.mem_filter.mpr ⟨low.1,by
    rw [CrossG.height_low low.1 low.2]
    exact Nat.ceil_pos.mpr (by linarith only [high])⟩

theorem Transfer.adjust (T : Transfer P q t h X r a l w m)
    (E : P.Event q t h X i j r) (high : (q:ℝ)+1 ≤ h+a)
    (fail : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w+P.G.card-(promote P q h X a).card) < m + P.bidD q t h w) :
    ∃ (V : Finset ι) (p : ℕ), V ⊆ promote P q h X a ∧
      V.card = min w (promote P q h X a).card ∧ 0 < p ∧
      AdjustedTransfer P q t h X r a (V.card * ⌈h-((q:ℝ)-a)⌉₊) V.card l (w-V.card) p ∧
      (w-V.card = 0 ∨ V = promote P q h X a) ∧
      (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ < (P.Gᶜ ∩ owners X).card := by
  let U := promote P q h X a
  let D := ⌈h-((q:ℝ)-a)⌉₊
  have pos : 0 < D := Nat.ceil_pos.mpr (by linarith only [high])
  have size : U.card ≤ P.G.card :=
    Finset.card_le_card ((promote_sub P q h X a).trans (oldLower_sub P X))
  obtain ⟨V,sub,k⟩ := Finset.exists_subset_card_eq (s := U) (min_le_right w U.card)
  have less : V.card ≤ w := by omega
  have cap := Finset.card_le_card sub
  have ordered := E.bidD_mono (show w ≤ w+P.G.card-U.card by omega)
  have cmp := E.bidD_mono (show w-V.card ≤ w by omega)
  have lip := E.bidD_inc (show w-V.card ≤ w by omega)
  have enough := Nat.le_mul_of_pos_right V.card pos
  have part := Nat.mul_le_mul_right D cap
  change U.card*D + P.bidD q t h (w+P.G.card-U.card) < m + P.bidD q t h w at fail
  have room := T.cap
  let p := m + P.bidD q t h w - (V.card*D + P.bidD q t h (w-V.card))
  have balance : V.card*D + p + P.bidD q t h (w-V.card) = m + P.bidD q t h w := by
    unfold p; omega
  have both : w-V.card = 0 ∨ V = U := by
    by_cases eq : w ≤ U.card
    · exact Or.inl (by omega)
    exact Or.inr (Finset.eq_of_subset_of_card_le sub (by omega))
  refine ⟨V,p,sub,k,by unfold p; omega,⟨⟨?_,T.bound.down (by omega),?_⟩,
    by omega⟩,both,by change U.card * D < _; omega⟩
  · have := T.stock
    omega
  have pay := T.pay
  change P.s 0 + V.card*D + p + P.bidD q t h (w-V.card) = _
  omega

end Selection
end EFX.Board
