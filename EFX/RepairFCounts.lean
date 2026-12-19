import EFX.RepairFData

noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense Selection
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l p : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v e : ι}
variable {L : Frame P q t h X i j r a l w b m}
variable {V C U D : Finset ι} {Y : Allocation ι}


namespace Exchange
omit [Fintype ι] in
theorem flags {M N : Finset ι} (sub : M ⊆ N) : (∑ v ∈ N, flag M v) = M.card := by
  have e : (∑ v ∈ N, flag M v) = (N ∩ M).card := by
    simp only [flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 1
  rw [e,Finset.inter_eq_right.mpr sub]

variable (H : Exchange L z p Y d V C U D)
include H

theorem flow (v : ι) :
    redeal h Y C U D v 0 + ⌊h⌋₊ * flag U v =
      Y v 0 + flag (U ∪ C) v + ⌊h⌋₊ * flag D v ∧
    redeal h Y C U D v 1 + flag U v ≤ Y v 1 := by
  by_cases r : v ∈ U ∪ C
  · simp only [redeal,flag,if_pos r]
    rcases Finset.mem_union.mp r with k|k
    · obtain ⟨y,pos,_,e⟩ := H.low v (H.sub k)
      by_cases c : v ∈ D <;>
        simp [c,k,e,ab,cb,labels.fst,labels.snd,single] <;> omega
    have no : v ∉ U := fun a => Finset.disjoint_left.mp H.disjoint (H.sub a) k
    by_cases c : v ∈ D <;>
      simp [c,no,H.title v k,ab,cb,labels.fst,labels.snd,single]
    omega
  have nu : v ∉ U := fun k => r (Finset.mem_union_left _ k)
  have nd : v ∉ D := fun k => r (Finset.mem_sdiff.mp (H.pure k)).1
  simp only [redeal,if_neg r,flag,if_neg nu,if_neg nd,mul_zero,Nat.add_zero,le_refl,and_self]

theorem sumA :
    (∑ v ∈ P.Gᶜ, redeal h Y C U D v 0) =
      (∑ v ∈ P.Gᶜ, Y v 0) + p + (P.Gᶜ ∩ owners X).card := by
  have g := Finset.sum_congr (rfl : P.Gᶜ = P.Gᶜ) (fun u _ => (H.flow u).1)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,flags H.unionF,flags (H.sub.trans H.lows),
    flags H.pureF,H.size,H.take,H.amount] at g
  omega

theorem sumB :
    (∑ v ∈ P.Gᶜ, redeal h Y C U D v 1) + p ≤ ∑ v ∈ P.Gᶜ, Y v 1 := by
  have g := Finset.sum_le_sum (s := P.Gᶜ) (fun u _ => (H.flow u).2)
  rwa [Finset.sum_add_distrib,flags (H.sub.trans H.lows),H.take] at g

theorem third (f : v ∉ P.G) :
    redeal h Y C U D v 2 = flag ((U ∪ C) \ D) v := by
  by_cases r : v ∈ U ∪ C
  · by_cases e : v ∈ D <;>
      simp only [redeal,flag,Finset.mem_sdiff,r,true_and,e] <;>
      simp [ab,cb,single,labels.thd]
  have eq : Y v 2 = 0 := by
    by_cases vd : v = d
    · obtain ⟨_,_,_,e⟩ := H.donor
      simp [vd,e,ab,labels.thd]
    by_cases kv : v ∈ V
    · obtain ⟨_,_,_,e⟩ := H.low v kv
      simp [e,ab,labels.thd]
    have nc : v ∉ C := fun a => r (Finset.mem_union_right _ a)
    simp [(H.other v f vd kv nc).1,ab,labels.thd]
  simp only [redeal,eq,flag,Finset.mem_sdiff,r,false_and,if_false]

theorem sumC :
    (∑ v ∈ P.Gᶜ, redeal h Y C U D v 2) = (P.Gᶜ ∩ owners X).card := by
  have sub : D ⊆ U ∪ C := H.pure.trans Finset.sdiff_subset
  rw [Finset.sum_congr rfl (fun v h => H.third (Finset.mem_compl.mp h)),
    flags (Finset.sdiff_subset.trans H.unionF),Finset.card_sdiff_of_subset sub,H.size,H.amount]
  omega

end Exchange
end EFX.Board.BidFirst.Shifted
