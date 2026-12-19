import EFX.IntegerCrossPay
import EFX.IntegerCrossAdjust

/-! The G assignment at an exact two-group crossing, including the possible
weak final F bid. The A balance is exact, with no restriction on the sign
of the original shortfall. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense IntegerCross
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j u x : ι}
variable {W V : Finset ι}

theorem crossData (E : P.Event q t h X i j r)
    (one : (q:ℝ)+1 ≤ h+a) (step : (promote P q h X a).Nonempty) :
    Data P.G (oldLower P X) (P.G ∩ owners X) P.rho (h-((q:ℝ)-a)) := by
  refine ⟨Finset.filter_subset _ _,Finset.inter_subset_left,?_,by linarith,
    fun _ g => rhoG g,step,⟨i,by simp [E.inside,E.winner]⟩⟩
  apply Finset.disjoint_left.mpr
  intro u hu cu
  have lo := (Finset.mem_filter.mp hu).2
  simp [lo] at cu

theorem integer_cross_G (E : P.Event q t h X i j r) (H : Support P q t h X a)
    (one : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t)
    (step : (promote P q h X a).Nonempty)
    (lo : (oldLower P X).card + P.bidD q t h (w-P.G.card) ≤ m)
    (hi : m ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w-(promote P q h X a).card)) :
    ∃ Y save k, IntegerCrossG P q t h X a Y save k ∧ 0 < k ∧ k ≤ P.G.card ∧
      save + P.bidD q t h (w-k) = m ∧
      (2 ≤ k ∨ P.bidD q t h (w-k-1) < P.bidD q t h (w-k)) := by
  have D := crossData E one step
  obtain ⟨W,V,b,β,S,c,extra⟩ := D.ready
    (fun _ _ le => E.bidD_inc le) (fun _ _ le => E.bidD_mono le) hi lo
  let Y := CrossG.give P q t h X a W V b
  let save := m - P.bidD q t h (w-W.card)
  have kw := Finset.card_le_card S.sub
  have low : V.card ≤ (W ∩ oldLower P X).card * (⌈h-((q:ℝ)-a)⌉₊ - b) := by
    by_cases v : V.Nonempty
    · have p : b < ⌈h-((q:ℝ)-a)⌉₊ := Nat.lt_ceil.mpr (by linarith only [S.tie v,S.one])
      exact (Finset.card_le_card S.raised).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    · rw [Finset.not_nonempty_iff_eq_empty.mp v,Finset.card_empty]
      exact Nat.zero_le _
  simp only [tally] at c
  have budget : save + P.bidD q t h (w-W.card) = m := by unfold save; omega
  obtain ⟨A,B,C⟩ := CrossG.stocks (t:=t) S
  refine ⟨Y,save,W.card,⟨?_,B,C,fun _ g => (CrossG.own S E g).1,
    fun _ g _ gx => CrossG.guard S E H bare g gx,
    fun _ f _ gx => CrossG.outer S E H bare f gx⟩,
    Finset.card_pos.mpr (D.someLow.mono S.start),kw,budget,extra⟩
  unfold Y
  omega

theorem Transfer.crossG {l : ℕ} (_T : Transfer P q t h X r a l w m)
    (M : Mode P q t h X i j r a)
    (one : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t)
    (step : (promote P q h X a).Nonempty) (excess : (oldLower P X).card ≤ m)
    (hi : m + P.bidD q t h w ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w+P.G.card-(promote P q h X a).card)) :
    ∃ Y save k, IntegerCrossG P q t h X a Y save k ∧ 0 < k ∧ k ≤ P.G.card ∧
      save + P.bidD q t h (w+P.G.card-k) = m + P.bidD q t h w ∧
      (2 ≤ k ∨ P.bidD q t h (w+P.G.card-k-1) < P.bidD q t h (w+P.G.card-k)) := by
  exact integer_cross_G M.toEvent M.support one bare step
    (by rw [Nat.add_sub_cancel]; exact Nat.add_le_add_right excess _) hi

end EFX.Board.Selection
