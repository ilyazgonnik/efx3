import EFX.BonusFinish
import EFX.ActiveCertificate

noncomputable section
namespace EFX.Board.Bonus
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h p y : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {N W C V Z O : Finset ι} {α S : ι → ℝ}

namespace Plan
variable (L : Plan P q h C V W α S)
include L

theorem sum (H : P.Book q t h X r) (f : P.Gᶜ \ C = P.Gᶜ \ owners X)
    (cw : V.card + W.card = (uppers X).card + z) :
    (∑ k ∈ P.G, count P q C V W k) = Jump.B P.G q X + z := by
  have a := Finset.card_sdiff_add_card_inter P.G C
  have b := Finset.card_sdiff_add_card_inter P.G (owners X)
  rw [Active.card_owner H L.copies f] at a
  have eq : (P.G \ C).card = (P.G \ owners X).card := by omega
  rw [Active.sum_on_G L.menu,sum_count,eq,b_count H.choice]
  omega

theorem extra_paid (k : ι) :
    (flag V k : ℝ) + flag W k ≤ (h-q)*((flag V k : ℝ) + flag W k) + α k :=
  le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [L.height]))
    (le_add_of_nonneg_right (L.price k))

theorem ordinary : ∀ k ∈ P.G, k ∉ C →
    q ≤ count P q C V W k ∧ (count P q C V W k : ℝ) ≤ bill P q h C V W α k := by
  intro k g c
  have o : flag (P.G \ C) k = 1 := by simp [flag,g,c]
  rw [count,o,Nat.mul_one]
  refine ⟨by omega,?_⟩
  rw [bill,if_neg c,if_pos g,Nat.cast_add,Nat.cast_add]
  linarith only [L.extra_paid k]

theorem mixed : ∀ k ∈ C, h + count P q C V W k ≤ bill P q h C V W α k := by
  intro k c
  have o : flag (P.G \ C) k = 0 := by simp [flag,c]
  rw [count,o,Nat.mul_zero,zero_add,bill,if_pos c,Nat.cast_add]
  linarith only [L.extra_paid k]

theorem g_cost : Active.paid P h (bill P q h C V W α) ≤
    ((P.G \ C).card - ((P.G \ C) ∩ (V ∪ W)).card) * ⌈h-q⌉₊ := by
  let T := (P.G \ C) ∩ (V ∪ W)
  have sub : T ⊆ P.G \ C := Finset.inter_subset_left
  let cost := fun i => ⌈h - bill P q h C V W α i⌉₊
  have zero : ∑ i ∈ T, cost i = 0 := Finset.sum_eq_zero
    (fun i hi => Nat.ceil_eq_zero.mpr (sub_nonpos.mpr (L.vprice i hi)))
  have eq : ∑ i ∈ P.G \ C, cost i = ∑ i ∈ P.G, cost i := by
    apply Finset.sum_subset Finset.sdiff_subset
    intro i g no
    have c : i ∈ C := by
      by_contra h
      exact no (Finset.mem_sdiff.mpr ⟨g,h⟩)
    exact Nat.ceil_eq_zero.mpr (sub_nonpos.mpr (L.cprice i c))
  change ∑ i ∈ P.G, cost i ≤ ((P.G \ C).card - T.card) * _
  rw [← eq,← Finset.sum_sdiff sub,zero,add_zero]
  refine le_trans (Finset.sum_le_sum (g := fun _ => ⌈h-q⌉₊) ?_) ?_
  · exact fun i hi => Nat.ceil_mono (sub_le_sub_left (L.gprice i (Finset.mem_sdiff.mp hi).1) h)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_sdiff_of_subset sub]

theorem g_savings (H : P.Book q t h X r)
    (f : P.Gᶜ \ C = P.Gᶜ \ owners X)
    (many : (uppers X).card ≤ ((P.G \ C) ∩ (V ∪ W)).card) :
    Active.paid P h (bill P q h C V W α) +
      (((P.G \ C) ∩ (V ∪ W)).card - (uppers X).card) * ⌈h-q⌉₊ ≤ Active.old P q t h X := by
  have b := H.original_lower
  unfold originalCost at b
  have lower := Nat.le_of_add_le_add_left b
  refine le_trans (Nat.add_le_add_right L.g_cost _) (le_trans ?_ lower)
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have a := Finset.card_sdiff_add_card_inter P.G C
  rw [Active.card_owner H L.copies f] at a
  have e := Finset.card_sdiff_add_card_inter P.G (owners X)
  have d : ((P.G \ C) ∩ (V ∪ W)).card ≤ (P.G \ C).card :=
    Finset.card_le_card Finset.inter_subset_left
  omega

theorem saves (H : P.Book q t h X r) (hard : h-q < t) (f : P.Gᶜ \ C = P.Gᶜ \ owners X)
    (many : (uppers X).card ≤ ((P.G \ C) ∩ (V ∪ W)).card)
    (cw : V.card + W.card = (uppers X).card + z) :
    Active.Savings P q t h X z (bill P q h C V W α) := by
  have cost := L.g_savings H f many
  refine ⟨by omega,fun ne => by linarith only [hard,ne],?_⟩
  intro two
  let T := (P.G \ C) ∩ (V ∪ W)
  have a : V.card ≤ T.card := Finset.card_le_card
    (fun _ v => Finset.mem_inter.mpr ⟨L.first v,Finset.mem_union_left _ v⟩)
  have b : (W \ C).card ≤ T.card := by
    apply Finset.card_le_card
    intro j u
    obtain ⟨w,c⟩ := Finset.mem_sdiff.mp u
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨L.second w,c⟩,Finset.mem_union_right _ w⟩
  have c : (W ∩ C).card ≤ (P.G ∩ owners X).card := by
    rw [← Active.card_owner H L.copies f]
    exact Finset.card_le_card (Finset.inter_subset_inter L.second (Finset.Subset.refl _))
  have d := Finset.card_sdiff_add_card_inter W C
  have e := Nat.mul_le_mul_left (T.card - (uppers X).card) two
  unfold T at a b e
  omega

theorem certificate (H : P.Book q t h X r) (hard : h-q < t)
    (f : P.Gᶜ \ C = P.Gᶜ \ owners X)
    (many : (uppers X).card ≤ ((P.G \ C) ∩ (V ∪ W)).card)
    (cw : V.card + W.card = (uppers X).card + z)
    (high : ∀ i, ((q : ℝ)+1)*P.R i ≤ q+t+S i) :
    Active.Certificate P q t h X z (count P q C V W) C (bill P q h C V W α) S := by
  refine ⟨L.menu,Active.card_owner H L.copies f,L.sum H f cw,L.ordinary,L.mixed,?_,
    L.saves H hard f many cw⟩
  intro k _
  exact max_le (L.title k) (max_le (L.lower k) (by linarith only [high k]))

end Plan
end EFX.Board.Bonus
