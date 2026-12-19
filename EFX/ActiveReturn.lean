import EFX.ActiveGuard
import EFX.ActiveCertificate

/-! Pull a shifted certificate back to the original true rows. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z n l : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Active
open Dense
variable {B : ι → ℕ} {C : Finset ι} {π S : ι → ℝ} {u k : ι}

def back (P : Board ι) (q : ℕ) (t h a : ℝ) (S : ι → ℝ) (u : ι) :=
  if u ∈ P.G then S u + a else P.surplus q t h u

theorem restrict_flag (g : k ∈ P.G) (C : Finset ι) :
    flag (P.G ∩ C) k = flag C k := by simp [flag,g]

theorem transfer (E : P.Event q t h X i j r) (D : Support P q t h X a)
    (H : Certificate (lift P D.disc) q (t+a) (h+a) X z B C π S) :
    Guard P q t h X a B (P.G ∩ C) (fun k => π k - a) (back P q t h a S) := by
  have rise (u : ι) (g : u ∈ P.G) : net P q t h X a u ≤ S u + a := by
    rw [← lift_surplus E D g]
    exact add_le_add_right (H.preserve u g) _
  refine ⟨Finset.inter_subset_left,H.copies,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k f; simp [back,f]
  · intro k
    by_cases g : k ∈ P.G
    · simpa [back,g] using rise k g
    simp [back,net,g]
  · intro k g
    rw [back,if_pos g]
    exact le_add_of_nonneg_left
      (((lift P D.disc).surplus_nn q (t+a) (h+a) k).trans (H.preserve k g))
  · intro k g nc
    have v := H.ordinary k g (fun c => nc (Finset.mem_inter.mpr ⟨g,c⟩))
    exact ⟨v.1,sub_le_sub_right v.2 a⟩
  · intro k c
    linarith only [H.mixed k (Finset.mem_inter.mp c).2]
  · intro k g
    have own := H.menu.own k
    rw [lift_R,← P.rho_in g,lift_KG D.disc g] at own
    rw [back,if_pos g,BidFirst.bill,coordsA,coordsB,coordsC,restrict_flag g]
    by_cases c : k ∈ C
    · have ac := H.menu.accurate k c
      rw [lift_KG D.disc g] at ac
      rw [max_eq_right ac] at own
      rw [Nat.cast_zero]
      linarith only [own]
    simp only [flag,if_neg c,Nat.cast_zero,zero_mul] at own ⊢
    linarith only [own]
  · intro u g k f
    have dem := H.menu.demand u k
    rw [lift_R,← P.rho_in g,lift_KG D.disc g] at dem
    rw [back,if_pos g,restrict_flag f]
    linarith only [dem]
  · exact fun k g nc => H.menu.ordinary k (fun c => nc (Finset.mem_inter.mpr ⟨g,c⟩))
  · exact fun k c => H.menu.mixed k (Finset.mem_inter.mp c).2
  · intro k _ b u g
    have up := H.menu.upper k b u
    rw [lift_R,← P.rho_in g] at up
    rw [back,if_pos g]
    linarith only [up]

theorem translate_cost (P : Board ι) (h a : ℝ) (X : ι → Jump.Pick) (π : ι → ℝ)
    (ha : 0 ≤ a) : P.activeCost h X (fun k => π k-a) =
      (P.Gᶜ \ owners X).card * ⌈h⌉₊ + paid (lift P ha) (h+a) π := by
  unfold activeCost paid
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [show h - (π k-a) = h+a-π k by ring]

structure Account (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (z : ℕ) (B : ι → ℕ) (C : Finset ι) (π S : ι → ℝ) : Prop where
  menu : P.ActiveMenu q t h X a B C π S
  sum : (∑ k ∈ P.G, B k) = Jump.B P.G q X + z
  weak : P.activeCost h X π ≤ cost P q t h X a
  strong : (q : ℝ)+t < h →
    P.activeCost h X π + z ≤ cost P q t h X a + (P.G ∩ owners X).card
  broad : 2 ≤ ⌈h+a-q⌉₊ →
    P.activeCost h X π + z ≤ cost P q t h X a + (P.G ∩ owners X).card + (uppers X).card

theorem pull (E : P.Event q t h X i j r) (D : Support P q t h X a)
    (high : (q : ℝ)+1 ≤ h+a)
    (H : Certificate (lift P D.disc) q (t+a) (h+a) X z B C π S) :
    Account P q t h X a z B (P.G ∩ C) (fun k => π k - a) (back P q t h a S) := by
  refine ⟨(transfer E D H).menu E D high,H.sum,?_,?_,?_⟩
  · rw [translate_cost P h a X π D.disc,paid_cost]
    exact Nat.add_le_add_left H.saves.weak _
  · intro low
    rw [translate_cost P h a X π D.disc,paid_cost,Nat.add_assoc,Nat.add_assoc _ (old ..)]
    exact Nat.add_le_add_left (H.saves.strong (by linarith only [low])) _
  · intro wide
    rw [translate_cost P h a X π D.disc,paid_cost,Nat.add_assoc,Nat.add_assoc _ (old ..),
      Nat.add_assoc _ (old .. + _)]
    exact Nat.add_le_add_left (H.saves.broad wide) _

end Active
end EFX.Board
