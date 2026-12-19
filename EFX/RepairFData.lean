import EFX.SecondStopData

/-! A choice by cardinalities. Any p physical lows U can be removed.
Choose the p new pure recipients D in U ∪ C, outside the original F
titles and including all of U outside those titles. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense Selection
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l p : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v e : ι}
variable {L : Frame P q t h X i j r a l w b m}
variable {V C U D : Finset ι} {Y : Allocation ι}


structure Exchange (L : Frame P q t h X i j r a l w b m) (z p : ℕ) (Y : Allocation ι)
    (d : ι) (V C U D : Finset ι) : Prop extends Stopped L z Y d V C where
  sub : U ⊆ V
  take : U.card = p
  whole : U \ (P.Gᶜ ∩ owners X) ⊆ D
  pure : D ⊆ (U ∪ C) \ (P.Gᶜ ∩ owners X)
  amount : D.card = p

theorem Stopped.exchange (H : Stopped L z Y d V C) (room : p ≤ m) :
    ∃ U D, Exchange L z p Y d V C U D := by
  obtain ⟨U,_,sub,card⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset V)
    (by simp) (room.trans_eq H.count.symm)
  have part : U \ (P.Gᶜ ∩ owners X) ⊆ (U ∪ C) \ (P.Gᶜ ∩ owners X) :=
    Finset.sdiff_subset_sdiff Finset.subset_union_left (fun _ h => h)
  have lc : (U \ (P.Gᶜ ∩ owners X)).card ≤ p :=
    (Finset.card_le_card Finset.sdiff_subset).trans_eq card
  have big : p ≤ ((U ∪ C) \ (P.Gᶜ ∩ owners X)).card := by
    have n := Finset.card_sdiff_add_card_inter (U ∪ C) (P.Gᶜ ∩ owners X)
    rw [Finset.card_union_of_disjoint (Disjoint.mono_left sub H.disjoint),card,H.copies] at n
    have le : ((U ∪ C) ∩ (P.Gᶜ ∩ owners X)).card ≤ (P.Gᶜ ∩ owners X).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨D,all,ok,k⟩ := Finset.exists_subsuperset_card_eq part lc big
  exact ⟨U,D,H,sub,card,all,ok,k⟩

namespace Exchange

def roster (d : ι) (V U : Finset ι) := insert d (V \ U)

def redeal (h : ℝ) (Y : Allocation ι) (C U D : Finset ι) (u : ι) : Bundle :=
  if u ∈ U ∪ C then
    if u ∈ D then ab (⌊h⌋₊+1) 0 else cb 0 + single 0
  else Y u

variable (H : Exchange L z p Y d V C U D)
include H

theorem unionF : U ∪ C ⊆ P.Gᶜ := Finset.union_subset (H.sub.trans H.lows) H.titles
theorem pureF : D ⊆ P.Gᶜ := H.pure.trans (Finset.sdiff_subset.trans H.unionF)
theorem size : (U ∪ C).card = p + (P.Gᶜ ∩ owners X).card := by
  rw [Finset.card_union_of_disjoint (Disjoint.mono_left H.sub H.disjoint),H.take,H.copies]

theorem sideA : roster d V U ⊆ P.Gᶜ := by
  intro u g
  rcases Finset.mem_insert.mp g with rfl|f
  · exact Finset.mem_compl.mpr H.side
  exact H.lows (Finset.mem_sdiff.mp f).1

theorem untouched (g : u ∈ roster d V U) : u ∉ U ∪ C := by
  rcases Finset.mem_insert.mp g with e|f
  · subst u
    exact fun z => (Finset.mem_union.mp z).elim (fun s => H.omitV (H.sub s)) H.omitC
  obtain ⟨v,n⟩ := Finset.mem_sdiff.mp f
  exact fun z => (Finset.mem_union.mp z).elim n (Finset.disjoint_left.mp H.disjoint v)

theorem retained (g : u ∈ roster d V U) : redeal h Y C U D u = Y u :=
  if_neg (H.untouched g)

theorem untouched_pure (f : u ∉ P.G) (inactive : u ∉ roster d V U) (outside : u ∉ U ∪ C) :
    Y u = ab (⌊h⌋₊+1) 0 ∧ net P q t h X a u = 0 := by
  apply H.other u f
  · rintro rfl; exact inactive (Finset.mem_insert_self _ _)
  · intro v
    exact inactive (Finset.mem_insert_of_mem
      (Finset.mem_sdiff.mpr ⟨v,fun s => outside (Finset.mem_union_left _ s)⟩))
  exact fun s => outside (Finset.mem_union_right _ s)

theorem fixed (f : u ∉ P.G) (inactive : u ∉ roster d V U) :
    redeal h Y C U D u = ab (⌊h⌋₊+1) 0 ∨ redeal h Y C U D u = cb 0 + single 0 := by
  unfold redeal
  split
  · split <;> simp
  exact Or.inl (H.untouched_pure f inactive (by assumption)).1

end Exchange
end EFX.Board.BidFirst.Shifted
