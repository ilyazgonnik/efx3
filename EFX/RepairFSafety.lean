import EFX.RepairFData
import EFX.FundedSeed

noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense Selection
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l p : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v e : ι}
variable {L : Frame P q t h X i j r a l w b m}
variable {V C U D : Finset ι} {Y : Allocation ι}


namespace Exchange
theorem paired : cb 0 + single 0 = triple 0 1 2 1 0 1 := by
  funext g
  rcases labels.cover g with rfl|rfl|rfl <;> simp [cb,single,labels.fst,labels.snd,labels.thd]

variable (H : Exchange L z p Y d V C U D)
include H

theorem frozen (f : u ∉ P.G) (off : u ∉ roster d V U) :
    (⌊h⌋₊:ℝ)+1+net P q t h X a u ≤ bill P u (redeal h Y C U D u) := by
  by_cases changed : u ∈ U ∪ C
  · rw [redeal,if_pos changed]
    by_cases pure : u ∈ D
    · have n : X u ≠ none := fun e => (Finset.mem_sdiff.mp (H.pure pure)).2
        (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr f,(mem_owners X u).mpr e⟩)
      rw [if_pos pure,netOrd L.toEvent a f n,ab_bill,Nat.cast_succ,Nat.cast_zero,zero_mul]
    rw [if_neg pure,paired,ac_bill]
    rcases Finset.mem_union.mp changed with low|title
    · have orig : u ∈ P.Gᶜ ∩ owners X :=
        Classical.byContradiction fun z => pure (H.whole (Finset.mem_sdiff.mpr ⟨low,z⟩))
      have eq := (mem_owners X u).mp (Finset.mem_inter.mp orig).2
      linarith only [L.floor,netTitle L.toEvent a eq]
    have k := (le_max_left _ _).trans (H.paid u f)
    rw [H.title u title,cb_bill,Nat.cast_zero] at k
    linarith only [k]
  obtain ⟨eq,n⟩ := H.untouched_pure f off changed
  rw [redeal,if_neg changed,eq,n,ab_bill,Nat.cast_succ,Nat.cast_zero,zero_mul]

theorem protect (f : u ∉ P.G) :
    protectedF P q t h X a u ≤ bill P u (redeal h Y C U D u) := by
  by_cases act : u ∈ roster d V U
  · rw [H.retained act]; exact H.paid u f
  apply le_trans _ (H.frozen f act)
  apply max_le
  · linarith
  linarith only [L.first_support.title u,Nat.lt_floor_add_one h]

theorem retained_guard (sel : Selected P q t h X a b e z) (depth : b < z)
    (f : u ∉ P.G) (g : v ∉ P.G) (act : v ∈ roster d V U) :
    Safe P u (bill P u (redeal h Y C U D u)) (redeal h Y C U D v) := by
  rw [H.retained act]
  by_cases good : u ∈ roster d V U
  · rw [H.retained good]
    exact H.safe u f v g
  have le : guardFloor L (roster d V U) u ≤ bill P u (redeal h Y C U D u) := by
    rw [guardFloor,if_neg f,if_neg good]
    exact H.frozen f good
  rcases Finset.mem_insert.mp act with eq|k
  · obtain ⟨y,_,cap,shape⟩ := H.donor
    rw [eq,shape]
    exact (donor_cap L good cap).mono le
  obtain ⟨y,_,cap,shape⟩ := H.low v (Finset.mem_sdiff.mp k).1
  rw [shape]
  exact (normal_cap L sel depth good cap).mono le

theorem internal (sel : Selected P q t h X a b e z) (depth : b < z)
    (f : u ∉ P.G) (g : v ∉ P.G) :
    Safe P u (bill P u (redeal h Y C U D u)) (redeal h Y C U D v) := by
  by_cases act : v ∈ roster d V U
  · exact H.retained_guard sel depth f g act
  have paid := max_le_iff.mp (H.protect f)
  have le : (⌊h⌋₊:ℝ) ≤ bill P u (redeal h Y C U D u) :=
    (le_add_of_nonneg_right (L.net_nn u)).trans paid.1
  rcases H.fixed g act with pure|ac
  · rw [pure]
    apply a_safe
    rw [Nat.cast_succ]
    exact add_le_add le le_rfl
  rw [ac,paired]
  exact ac_safe ((L.toEvent.book.one.trans L.floorR).trans le) paid.2

end Exchange
end EFX.Board.BidFirst.Shifted
