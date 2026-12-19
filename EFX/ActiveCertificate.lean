import EFX.CommonMenu
import EFX.ActiveLift

/-! Accounting shared by an ordinary premium and a two-quota premium. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z n l : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Active
open Dense
variable {B : ι → ℕ} {C : Finset ι} {π S : ι → ℝ} {u k : ι}

def old (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) :=
  ∑ u ∈ P.G \ owners X, ⌈h - tag q t h X u⌉₊

def paid (P : Board ι) (h : ℝ) (π : ι → ℝ) :=
  ∑ u ∈ P.G, ⌈h - π u⌉₊

structure Savings (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (z : ℕ) (π : ι → ℝ) :
    Prop where
  weak : paid P h π ≤ old P q t h X
  strong : (q : ℝ)+t < h →
    paid P h π + z ≤ old P q t h X + (P.G ∩ owners X).card
  broad : 2 ≤ ⌈h-q⌉₊ →
    paid P h π + z ≤ old P q t h X + (P.G ∩ owners X).card + (uppers X).card

structure Certificate (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (z : ℕ) (B : ι → ℕ) (C : Finset ι) (π S : ι → ℝ) : Prop where
  menu : P.CommonMenu q h B C π S
  copies : (P.G ∩ C).card = (P.G ∩ owners X).card
  sum : (∑ k ∈ P.G, B k) = Jump.B P.G q X + z
  ordinary : ∀ k ∈ P.G, k ∉ C → q ≤ B k ∧ (B k : ℝ) ≤ π k
  mixed : ∀ k ∈ C, h + B k ≤ π k
  preserve : ∀ k ∈ P.G, P.surplus q t h k ≤ S k
  saves : Savings P q t h X z π

theorem paid_cost (P : Board ι) (q : ℕ) (t h a : ℝ) (X : ι → Jump.Pick) :
    cost P q t h X a = (P.Gᶜ \ owners X).card * ⌈h⌉₊ + old P q (t+a) (h+a) X := by
  unfold cost old
  congr 1
  rw [← Finset.sum_filter_of_ne (p := fun u => u ∈ P.G ∧ X u ≠ none)
    (by intro u _ e; by_contra ne; simp [height,ne] at e)]
  have eq : Finset.univ.filter (fun u => u ∈ P.G ∧ X u ≠ none) = P.G \ owners X := by
    ext; simp
  rw [eq]
  apply Finset.sum_congr rfl
  intro u g
  obtain ⟨gu,ou⟩ := Finset.mem_sdiff.mp g
  have ne : X u ≠ none := fun w => ou ((mem_owners X u).mpr w)
  rw [height,if_pos ⟨gu,ne⟩]
  congr 1
  cases e : X u with
  | none => exact (ne e).elim
  | some b =>
    cases b <;> simp [rate,tag,Sweep.price,e] <;> ring

theorem sum_on_G (H : P.CommonMenu q h B C π S) : (∑ k ∈ P.G, B k) = ∑ k, B k := by
  apply Finset.sum_subset (Finset.subset_univ P.G)
  intro k _ ng
  exact H.outside k ng

theorem card_owner (H : P.Book q t h X r) (c : C.card = P.s 2)
    (f : P.Gᶜ \ C = P.Gᶜ \ owners X) : (P.G ∩ C).card = (P.G ∩ owners X).card := by
  have a := Finset.card_sdiff_add_card_inter P.Gᶜ C
  have b := Finset.card_sdiff_add_card_inter P.Gᶜ (owners X)
  have split (U : Finset ι) : (P.G ∩ U).card + (P.Gᶜ ∩ U).card = U.card := by
    rw [Finset.inter_comm, Finset.inter_comm P.Gᶜ]
    have e : U ∩ P.Gᶜ = U \ P.G := by ext; simp
    rw [e,add_comm]
    exact Finset.card_sdiff_add_card_inter _ _
  rw [f] at a
  have copy : C.card = (owners X).card := c.trans (H.copies.symm.trans (c_count X))
  have := split C
  have := split (owners X)
  omega

end Active
end EFX.Board
