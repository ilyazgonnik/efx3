import EFX.IntegerCrossSmall
import EFX.SecondRepair
import EFX.SecondDirect

/-! For a short residual inventory, the elementary constructions
eliminate all states except an underfunded promotion with failed
integer test. The latter can be submitted to the replacement lemma. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted.Frame
open Dense Selection
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m l : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j : ι}

variable (L : Frame P q t h X i j r a l w b m)
    (M : Mode P q t h X i j r a)
    (high : (q:ℝ)+1 ≤ h+a) (wide : 2 ≤ ⌈h+a-q⌉₊)
    (reg : ∀ u ∈ P.G, P.shift q (h+a) u ≠ 0)
    (ne : ∀ u ∈ P.G, P.R u ≠ t+a)

include L M high wide reg ne

theorem short_failure (small : w ≤ P.G.card) (no : ¬ Solvable P.v P.s) :
    h ≤ q+t ∧ 0 < (promote P q h X a).card ∧
    (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ < (P.Gᶜ ∩ owners X).card ∧
    w < b+1+m+(P.G ∩ owners X).card+(uppers X).card ∧
    (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w-(promote P q h X a).card) < b+1+m+(P.Gᶜ ∩ owners X).card := by
  have left := L.open_count no
  obtain ⟨bare,short⟩ := L.small_bounds high reg ne small left no
  have scarce := short wide
  have k : (P.G ∩ owners X).card ≤ P.s 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq
      ((c_count X).symm.trans M.toEvent.copies)
  have pos : 0 < (promote P q h X a).card := by
    by_contra! notpos
    apply no
    apply L.direct bare _ (by omega)
    intro u g lu
    by_contra! lt
    have b : u ∈ intense P q h a X := Finset.mem_filter.mpr
      ⟨g,lu,(Nat.le_ceil _).trans_lt lt⟩
    rw [promoted_eq] at notpos
    exact Nat.not_lt_of_ge notpos (Finset.card_pos.mpr ⟨u,b⟩)
  have fail := lt_of_not_ge fun hi =>
    no (L.S.short_cross M high bare reg ne (Finset.card_pos.mp pos) small left.le hi)
  refine ⟨bare,pos,?_,scarce,fail⟩
  rw [promoted_eq] at pos
  rw [promoted_eq,show h-((q:ℝ)-a)=h+a-q by ring] at fail ⊢
  exact L.unfunded pos wide fail no

end EFX.Board.BidFirst.Shifted.Frame
