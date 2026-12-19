import EFX.ActiveEasy
import EFX.ActiveEnd
import EFX.IntegerCrossG

/-! The terminal menu at a specified price. This retains the exact number
of low recipients and the integer saving at that price. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z n l : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Active
open Dense
variable {U : Finset ι} {k : ι}

theorem at_price (H : P.Book q t h X r) (high : (q : ℝ)+1 ≤ h)
    (sub : U ⊆ P.G) (one : 1 ≤ p) (rich : ∀ i ∈ U, p ≤ P.R i)
    (poor : ∀ i ∉ U, P.R i ≤ p) (le : p ≤ h-q) :
    Certificate P q t h X U.card (P.bonusB q X U) (owners X) (P.bonusTag q t h X U p)
      (P.bonusNet q t h p) := by
  have M := H.bonus_menu sub one rich poor (Or.inr (Or.inl le))
  refine ⟨M,rfl,?_,?_,?_,?_,bonus_save H one sub high⟩
  · rw [sum_on_G M,b_count H.choice]
    simp only [bonusB,commonBase,Finset.sum_add_distrib,← Finset.mul_sum,sum_flag]
  · intro k g nc
    have ng : k ∉ P.Gᶜ \ owners X := fun v => Finset.mem_compl.mp (Finset.mem_sdiff.mp v).1 g
    have prem := H.premium
    rw [bonusB,commonBase,bonusTag,commonPrice,if_neg ng,tag,Sweep.price,if_neg nc]
    rw [show flag (P.G \ owners X) k = 1 from if_pos (Finset.mem_sdiff.mpr ⟨g,nc⟩),Nat.mul_one]
    refine ⟨by omega,?_⟩
    rw [Nat.cast_add,Nat.cast_add]
    have tr := le_mul_of_one_le_right (Nat.cast_nonneg (flag U k) (α:=ℝ)) one
    by_cases e : k ∈ uppers X
    · rw [if_pos e,show flag (uppers X) k = 1 from if_pos e,Nat.cast_one]
      linarith only [prem,tr]
    rw [if_neg e,show flag (uppers X) k = 0 from if_neg e,Nat.cast_zero]
    linarith only [tr]
  · intro k c
    have ne : k ∉ uppers X := fun e => (Finset.mem_sdiff.mp (H.hit.extra e)).2 c
    have ng : k ∉ P.Gᶜ \ owners X := fun v => (Finset.mem_sdiff.mp v).2 c
    have n : k ∉ P.G \ owners X := fun v => (Finset.mem_sdiff.mp v).2 c
    by_cases u : k ∈ U <;> simp only [bonusB,commonBase,bonusTag,commonPrice,if_neg ng,flag,
      if_neg n,if_neg ne,tag,Sweep.price,if_pos c] <;> simp [u]
    linarith only [one]
  · exact fun _ _ => le_add_of_nonneg_right (le_max_left _ _)

open Selection

theorem price_saves (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (one : 1 ≤ p)
    (sub : U ⊆ P.G) :
    paid P h (P.bonusTag q t h X U p) + (U ∩ oldLower P X).card *
      (⌈h-(q:ℝ)⌉₊ - ⌈h-q-p⌉₊) ≤ old P q t h X := by
  let D := P.G \ owners X
  have oldsum : (∑ k ∈ P.G, if k ∈ D then ⌈h-tag q t h X k⌉₊ else 0) = old P q t h X := by
    rw [← Finset.sum_filter]
    have e : P.G.filter (fun k => k ∈ D) = D := by ext; simp [D]
    rw [e]; rfl
  have su : U ∩ oldLower P X ⊆ P.G := fun _ e => sub (Finset.mem_inter.mp e).1
  rw [paid,← flag_sum su,Finset.sum_mul,← Finset.sum_add_distrib,← oldsum]
  apply Finset.sum_le_sum
  intro k g
  have ng : k ∉ P.Gᶜ \ owners X := fun v => Finset.mem_compl.mp (Finset.mem_sdiff.mp v).1 g
  rw [bonusTag,commonPrice,if_neg ng]
  by_cases chosen : k ∈ U ∩ oldLower P X
  · obtain ⟨ku,kl⟩ := Finset.mem_inter.mp chosen
    have low := (Finset.mem_filter.mp kl).2
    have diff : k ∈ D := by simp [D,low,g]
    have le : ⌈h-q-p⌉₊ ≤ ⌈h-(q:ℝ)⌉₊ := Nat.ceil_mono (by linarith only [one])
    rw [if_pos diff,show flag (U ∩ oldLower P X) k = 1 from if_pos chosen,
      show flag U k = 1 from if_pos ku]
    have eq : tag q t h X k = q := by simp [tag,Sweep.price,low]
    rw [eq,Nat.cast_one,one_mul,one_mul,← sub_sub]
    omega
  rw [show flag (U ∩ oldLower P X) k = 0 from if_neg chosen,zero_mul,add_zero]
  have ge : tag q t h X k ≤ tag q t h X k + (flag U k : ℝ) * p :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans one))
  by_cases c : k ∈ owners X
  · have hh : tag q t h X k = h := by rw [tag,Sweep.price,if_pos c]
    exact (Nat.ceil_eq_zero.mpr (sub_nonpos.mpr (hh.ge.trans ge))).le.trans (Nat.zero_le _)
  rw [if_pos (show k ∈ D from Finset.mem_sdiff.mpr ⟨g,c⟩)]
  exact Nat.ceil_mono (sub_le_sub_left ge h)

end Active
end EFX.Board
