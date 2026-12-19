import EFX.ExcessLong
import EFX.PromoteData
import EFX.TransferPromoted

noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Z A B : Finset ι} {Y : Allocation ι}

variable {saved bonus : ℕ} {R : Allocation ι}

theorem long_adjusted (M : Mode P q t h X i j r a)
    (D : AdjustedTransfer P q t h X r a saved bonus l w m)
    (probe : Probe P q t h w y d) (G : Adjusted P q t h X a saved bonus 0 R)
    (full : bonus < (positiveG P q t h X a).card →
      ∀ u ∉ P.G, (⌈h⌉₊:ℝ)-q+ell q h a+q*P.rho u ≤ h+P.surplus q t h u) :
    ∃ Z A, ∃ Y : Allocation ι, Seats P q t h X a d Z A ∅ ∧ A.card + m = (P.Gᶜ ∩ owners X).card ∧
      (∀ v ∈ P.G, Y v = R v) ∧
      (∀ v ∉ P.G, Y v = slot h (P.bidD q t h w) y d Z A ∅ v) ∧
      (∀ v, h + net P q t h X a v ≤ BidFirst.bill P v (Y v)) ∧
      (∀ u v, Safe P u (BidFirst.bill P u (Y u)) (Y v)) ∧
      supply Y 0 + l*P.Gᶜ.card = P.s 0 ∧ supply Y 1 + (w-y) + l*P.G.card = P.s 1 ∧
      supply Y 2 = P.s 2 := by
  have E := M.toEvent
  have W : Window P q t h X a w := ⟨D.bound,D.toAdjustedFunded.limit E⟩
  obtain ⟨Z,A,B,T,ac,bc⟩ := choose_seats E a probe.donor
    (show (P.Gᶜ ∩ owners X).card - m + 0 ≤ (P.Gᶜ ∩ owners X).card by omega)
  have empty := Finset.card_eq_zero.mp bc
  subst B
  have size : A.card + m = (P.Gᶜ ∩ owners X).card := by rw [ac,Nat.sub_add_cancel D.cap]
  have F : Frame P q t h X a w y y d Z A ∅ := ⟨T,probe,probe.small,Or.inl rfl⟩
  have g (v) (mem : v ∈ P.G) : h + net P q t h X a v ≤ BidFirst.bill P v (R v) :=
    by linarith only [G.own v mem,rhoG mem]
  have ext (u) (f : u ∉ P.G) : ∀ v ∈ P.G, Safe P u (BidFirst.bill P u (F.base u)) (R v) := by
    have fl := F.floor E W f
    exact G.outer u f _ fl (fun lt => (full (by omega) u f).trans fl)
  obtain ⟨own,safe⟩ := F.combined E M.support W g G.guard ext
  refine ⟨Z,A,combine P R F.base,T,size,fun _ v => if_pos v,fun _ v => if_neg v,own,safe,?_⟩
  exact F.total (Y := R) (c := 0) E W D.pay D.stock size
    (by simp [Nat.add_sub_of_le probe.small]) G.A G.B G.C

end EFX.Board.Selection.Excess
