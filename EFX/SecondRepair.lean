import EFX.SecondJoin
import EFX.SecondStop
import EFX.SecondCounts
import EFX.RepairF
import EFX.RepairG

/-! The repaired positions can absorb all remaining B copies at ordinary
sources. The final layer restoration then preserves the checked inequalities. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

variable {L : Frame P q t h X i j r a l w b m} {A V C : Finset ι} {Y W : Allocation ι}
variable {M c s N k : ℕ} {e : ι}

variable {p : ℕ} {T : Finset ι} {F G : Allocation ι}

theorem Stopped.finish (I : Stopped L z Y d V C)
    (H : RepairF L z p Y d A F) (J : RepairG L T G)
    (sel : Selected P q t h X a b e z) (depth : b < z)
    (nonempty : 0 < T.card) (wide : 2 ≤ ⌈h+a-q⌉₊)
    (pay : p + (P.Gᶜ ∩ owners X).card = T.card*⌈h+a-q⌉₊) :
    Solvable P.v P.s := by
  let f := ∑ k ∈ P.Gᶜ, F k 1
  let K := (P.G ∩ owners X).card
  let N := w-(f+K+T.card)
  obtain ⟨y,yz,dy⟩ := H.donor
  have lo : z ≤ f := by
    have up : F d 1 ≤ ∑ i ∈ P.Gᶜ, F i 1 := Finset.single_le_sum
      (fun i _ => Nat.zero_le (F i 1)) (H.side H.active)
    rw [dy,ab,labels.snd] at up
    exact yz.trans up
  have bt := H.Bcount
  have ot := I.extra
  have ck := splitC L.toEvent
  have fp := Nat.mul_le_mul_left T.card wide
  rw [Nat.mul_two] at fp
  have inc : f+K+T.card ≤ w := by unfold f K; omega
  have bound : f < w := by omega
  have room : f-z+N+z+1 ≤ w := by unfold N; omega
  have R := H.route J sel depth bound
  obtain ⟨W,k,_,Q,counts,_,last⟩ := R.run sel depth N room
  have eq : k = N := last.resolve_right (fun e => (Nat.lt_irrefl 0) e.1)
  apply close (l:=l) _ _ _ Q.safe
  · rw [counts,Pi.add_apply,split_sum]
    simp [parcel]
    have := J.Acount
    have := H.Acount
    have := I.budget
    omega
  · rw [counts,Pi.add_apply,split_sum,J.Bcount,L.toEvent.book.stock,L.S.stock]
    simp only [parcel,if_true]
    change _ + K + _ + f + k + _ = _
    unfold N at eq
    omega
  · rw [counts,Pi.add_apply,split_sum,J.Ccount,H.Ccount,ck]
    simp [parcel]

theorem Frame.repair (L : Frame P q t h X i j r a l w b m)
    (positive : 0 < (intense P q h a X).card) (wide : 2 ≤ ⌈h+a-q⌉₊)
    (low : (P.Gᶜ ∩ owners X).card ≤ (intense P q h a X).card*⌈h+a-q⌉₊)
    (high : (intense P q h a X).card*⌈h+a-q⌉₊ ≤ m + (P.Gᶜ ∩ owners X).card) :
    Solvable P.v P.s := by
  by_contra no
  obtain ⟨z,e,_,depth,sel,_,left⟩ := L.after no
  obtain ⟨Y,d,V,C,I⟩ := L.stop sel depth left no
  obtain ⟨A,F,H⟩ := I.repairF sel depth
    (p := (intense P q h a X).card*⌈h+a-q⌉₊ - (P.Gᶜ ∩ owners X).card) (by omega)
  obtain ⟨G,J⟩ := L.repairG
  exact no (I.finish H J sel depth positive wide (by omega))

theorem Frame.unfunded (L : Frame P q t h X i j r a l w b m)
    (positive : 0 < (intense P q h a X).card) (wide : 2 ≤ ⌈h+a-q⌉₊)
    (fail : (intense P q h a X).card*⌈h+a-q⌉₊ + P.bidD q t h (w-(intense P q h a X).card)
      < b+1+m+(P.Gᶜ ∩ owners X).card) (no : ¬ Solvable P.v P.s) :
    (intense P q h a X).card*⌈h+a-q⌉₊ < (P.Gᶜ ∩ owners X).card := by
  obtain ⟨_,_,_,depth,sel,_,left⟩ := L.after no
  have cap := (L.fund positive wide sel depth left fail).1
  exact lt_of_not_ge (fun le => no (L.repair positive wide le cap))

end EFX.Board.BidFirst.Shifted
