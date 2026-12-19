import EFX.RepairFCounts
import EFX.RepairFSafety

noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense Selection
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l p : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v e : ι}
variable {L : Frame P q t h X i j r a l w b m}
variable {V C U D : Finset ι} {Y : Allocation ι}


open Exchange

theorem Stopped.repairF (H : Stopped L z Y d V C)
    (sel : Selected P q t h X a b e z) (depth : b < z) (room : p ≤ m) :
    ∃ A W, RepairF L z p Y d A W := by
  obtain ⟨U,D,E⟩ := H.exchange room
  have dmem : d ∈ roster d V U := Finset.mem_insert_self _ _
  refine ⟨roster d V U,redeal h Y C U D,E.sideA,dmem,?_,?_,
      fun _ f off => E.fixed f off,fun _ f => E.protect f,fun _ f off => E.frozen f off,
      fun _ f _ g => E.internal sel depth f g,E.sumA,E.sumB,E.sumC⟩
  · obtain ⟨k,le,_,donor⟩ := H.donor
    exact ⟨k,le,(E.retained dmem).trans donor⟩
  intro v act ne
  have inV := (Finset.mem_sdiff.mp ((Finset.mem_insert.mp act).resolve_left ne)).1
  obtain ⟨k,pos,_,low⟩ := H.low v inV
  exact ⟨k,pos,(E.retained act).trans low⟩

end EFX.Board.BidFirst.Shifted
