import EFX.NarrowBare
import EFX.NarrowInit

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

variable {Z : Finset ι} {k : ι → ℕ} {π : Equiv.Perm ι} {c y : ℕ}
namespace Bare
variable (D : Bare L n R Z b z)
include D

theorem frame :
    Frame P (row0 P q Z b n z) (active P Z) (wallet P q) (R-z) := by
  simpa only [Finset.card_empty,add_zero] using D.toSeats.frame
    (w := wallet P q) ⟨_,D.active_b⟩ (fun _ => le_rfl)

theorem paid (l : ι) : h + L.net l ≤ BidFirst.bill P l (row0 P q Z b n z l) := by
  by_cases g : l ∈ P.G
  · exact D.toSeats.win l g
  by_cases c : l ∈ Z
  · have eq : h + L.net l = P.K l := D.entitled _ c
    rw [c_slot c,cb_bill,eq,Nat.cast_zero,zero_mul,zero_add]
  by_cases e : l = b
  · subst l
    rw [row0,D.toSeats.eqb,ab_bill,Nat.cast_sub (D.toSeats.smallE.trans (Nat.le_succ _)),
      Nat.cast_succ]
    exact D.holder
  have eq : L.net l = 0 := D.free l g c e
  have m : l ∈ plain P Z b := Finset.mem_erase.mpr ⟨e,Finset.mem_sdiff.mpr
    ⟨Finset.mem_compl.mpr g,c⟩⟩
  rw [p_slot m,ab_bill,eq,Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_mul,add_zero,add_zero]
  linarith only [D.narrow,L.disc]

theorem safe (l k : ι) : Safe P l (h+L.net l) (row0 P q Z b n z k) := by
  by_cases e : k = b
  · subst k
    rw [row0,D.toSeats.eqb]
    have g := D.selected.safe (q+1-n) l
    have eq := targetEq (h := h) (n := n) (by rw [D.toBase.ceiling]; exact D.rank.le)
    rw [D.toBase.ceiling] at eq
    rw [eq] at g
    exact g
  apply (D.toSeats.safe_other l e).mono
  unfold floor
  split <;> linarith only [L.hq]

theorem boot : State P (row0 P q Z b n z) (active P Z) (wallet P q) (fun _ => 0)
    (Equiv.refl ι) := by
  refine Seats.done (fun l => ?_) (fun u v => (D.safe u v).mono (D.paid u))
  change (q : ℝ)*P.rho l ≤ _
  exact le_trans (by linarith only [L.paid l,L.qh]) (D.paid l)

theorem first_cap : q+1-n ≤ P.s 0 := by
  have exactA := D.toSeats.first
  have bound := Finset.single_le_sum (s := Finset.univ) (f := fun l => row0 P q Z b n z l 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  change seat P q Z ∅ b n z b 0 ≤ _ at bound
  rw [D.toSeats.eqb,ab,BidFirst.labels.fst] at bound
  exact bound.trans exactA.le

theorem full_cap (m : u ∈ plain P Z b) : q+1 ≤ P.s 0 := by
  have bound := Finset.single_le_sum (s := Finset.univ) (f := fun l => row0 P q Z b n z l 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  change row0 P q Z b n z u 0 ≤ _ at bound
  rw [p_slot m,ab,BidFirst.labels.fst] at bound
  exact bound.trans D.toSeats.first.le

theorem strict_gap {Z₀ : Finset ι} {x : ℝ} (I : P.Input Z₀ x)
    {f j l : ℕ} (ff : f ≤ P.s 0) (jj : j ≤ R) (ll : l ≤ R) (u : ι) :
    P.K u + (j : ℝ)*P.rho u ≠ (f : ℝ)+l*P.rho u := by
  have y : R ≤ P.s 1 := by rw [D.stockB]; omega
  have ca : cb j ≤ P.s := by
    intro g
    rcases BidFirst.labels.cover g with rfl|rfl|rfl
    · simp [cb,BidFirst.labels.fst]
    · rw [cb,BidFirst.labels.snd]; exact jj.trans y
    · rw [cb,BidFirst.labels.thd]; exact P.copies
  have ba : ab f l ≤ P.s := by
    intro g
    rcases BidFirst.labels.cover g with rfl|rfl|rfl
    · rw [ab,BidFirst.labels.fst]; exact ff
    · rw [ab,BidFirst.labels.snd]; exact ll.trans y
    · simp [ab,BidFirst.labels.thd]
  intro eq
  have e := I.strict u _ _ ca ba (by
    rw [← bill_scale,← bill_scale,cb_bill,ab_bill,add_comm _ (P.K u),eq])
  have false := congrFun e 2
  simp [ab,cb,BidFirst.labels.thd] at false

theorem gap {Z₀ : Finset ι} {x : ℝ} (I : P.Input Z₀ x) :
    P.K b < (q : ℝ)+1-n + (z : ℝ)*P.rho b := by
  have g := D.strict_gap I D.first_cap (Nat.zero_le _) D.zle b
  rw [Nat.cast_sub (D.toSeats.smallE.trans (Nat.le_succ _)),Nat.cast_succ,Nat.cast_zero,
    zero_mul,add_zero] at g
  exact D.holderC.lt_of_ne g

theorem tie {Z₀ : Finset ι} {x : ℝ} (I : P.Input Z₀ x)
    (l : ι) (m : l ∈ plain P Z b) (c y : ℕ) (bc : c ≤ R) (by' : y ≤ R) :
    P.K l+c*P.rho l ≠ q+1+(y : ℝ)*P.rho l := by
  simpa using D.strict_gap I (D.full_cap m) bc by' l

end Bare

end EFX.Board.Narrow
