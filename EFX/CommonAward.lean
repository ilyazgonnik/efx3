import EFX.CommonPick

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {B : ι → ℕ} {C : Finset ι} {π S : ι → ℝ}

variable {U : Finset ι} {p : ℝ}
namespace Book
variable (H : P.Book q t h X r)
include H

theorem common_winner (i : ι) (c : i ∈ owners X) : 1 ≤ P.K i := by
  simpa [K,le_div_iff₀ (P.pos i 0)] using H.hit.wins i c

theorem common_own (i : ι) :
    (P.commonBase q X i : ℝ) * P.R i + (flag (owners X) i : ℝ) * max 1 (P.K i) =
      P.commonPrice q t h X i + P.surplus q t h i := by
  have a := H.choice i
  rcases e : X i with _ | y
  · rw [e] at a
    have c := H.common_winner i ((mem_owners X i).mpr e)
    simp [commonBase,commonPrice,flag,e,tag,Sweep.price,title_eq a,max_eq_right c]
  · rw [e] at a
    cases y
    · by_cases g : i ∈ P.G
      · simp [commonBase,commonPrice,flag,g,e,tag,Sweep.price,lower_eq a]
        ring
      · simp [commonBase,commonPrice,flag,g,e,lower_eq a,P.outside g]
    · have g : i ∈ P.G := a.2.2
      simp [commonBase,commonPrice,flag,g,e,tag,Sweep.price,upper_eq a]

theorem common_demand (i j : ι) :
    (P.commonBase q X j : ℝ) * P.R i + (flag (owners X) j : ℝ) * max 1 (P.K i) ≤
      P.commonPrice q t h X j + P.surplus q t h i := by
  have a := H.choice j
  rcases e : X j with _ | y
  · have title : max 1 (P.K i) ≤ h + P.surplus q t h i := by
      refine max_le (le_add_of_le_of_nonneg (H.one.trans H.base_le) (P.surplus_nn q t h i)) ?_
      linarith only [P.surplusC q t h i]
    simpa [commonBase,commonPrice,flag,e,tag,Sweep.price] using title
  · rw [e] at a
    cases y
    · by_cases g : j ∈ P.G
      · simp [commonBase,commonPrice,flag,g,e,tag,Sweep.price]
        linarith only [P.surplusB q t h i]
      · simpa [commonBase,commonPrice,flag,g,e] using P.surplus_nn q t h i
    · have g : j ∈ P.G := a.2.2
      simp [commonBase,commonPrice,flag,g,e,tag,Sweep.price]
      linarith only [P.surplusU q t h i]

theorem bonus_menu (sub : U ⊆ P.G) (one : 1 ≤ p)
    (rich : ∀ i ∈ U, p ≤ P.R i) (poor : ∀ i ∉ U, P.R i ≤ p)
    (ok : t ≤ h-q ∨ p ≤ h-q ∨ U = ∅) :
    P.CommonMenu q h (P.bonusB q X U) (owners X) (P.bonusTag q t h X U p)
      (P.bonusNet q t h p) := by
  have nn (i : ι) := le_max_left 0 (P.R i - p)
  have bound (i : ι) := le_max_right 0 (P.R i - p)
  refine ⟨H.depth,?_,?_,?_,(c_count X).symm.trans H.copies,H.common_winner,?_,?_,?_,?_,?_⟩
  · intro j g
    have nu : j ∉ U := fun m => g (sub m)
    have nt : j ∉ uppers X := fun m => g (Finset.mem_sdiff.mp (H.hit.extra m)).1
    rw [bonusB,commonBase,flag,flag,flag,if_neg nt,if_neg nu,if_neg (fun m => g (Finset.mem_sdiff.mp m).1)]
    simp
  · intro j _
    have b : q * flag (P.G \ owners X) j ≤ q := by
      exact mul_le_of_le_one_right (Nat.zero_le q) (flag_le _ _)
    unfold bonusB commonBase
    have := flag_le U j
    have := flag_le (uppers X) j
    omega
  · intro j cj
    have nt : j ∉ uppers X := fun m => (Finset.mem_sdiff.mp (H.hit.extra m)).2 cj
    have out : j ∉ P.G \ owners X := fun m => (Finset.mem_sdiff.mp m).2 cj
    simp only [bonusB,commonBase,flag,if_neg nt,if_neg out,mul_zero,add_zero,zero_add]
    exact flag_le _ _
  · intro i
    rw [bonusB,bonusTag,bonusNet,Nat.cast_add]
    by_cases u : i ∈ U
    · rw [show flag U i = 1 from if_pos u,Nat.cast_one,max_eq_right (sub_nonneg.mpr (rich i u))]
      linarith only [H.common_own i]
    rw [show flag U i = 0 from if_neg u,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (poor i u))]
    linarith only [H.common_own i]
  · intro i j
    rw [bonusB,bonusTag,bonusNet,Nat.cast_add]
    by_cases u : j ∈ U
    · rw [show flag U j = 1 from if_pos u,Nat.cast_one]
      linarith only [H.common_demand i j,bound i]
    rw [show flag U j = 0 from if_neg u,Nat.cast_zero]
    linarith only [H.common_demand i j,nn i]
  · intro i
    rw [bonusNet]
    linarith only [P.surplusB q t h i,H.base_le,nn i]
  · intro i
    rw [bonusNet]
    refine max_le ?_ ?_
    · linarith only [H.one,H.base_le,P.surplus_nn q t h i,nn i]
    linarith only [P.surplusC q t h i,nn i]
  · intro j b i
    rw [bonusNet]
    rcases ok with e|e|e
    · linarith only [P.surplusU q t h i,e,nn i]
    · linarith only [P.surplusB q t h i,e,bound i]
    have hb : q * flag (P.G \ owners X) j ≤ q :=
      mul_le_of_le_one_right (Nat.zero_le q) (flag_le _ _)
    have hz : flag U j = 0 := by simp [flag,e]
    rw [bonusB,commonBase,hz] at b
    have := flag_le (uppers X) j
    omega

end Book
end EFX.Board
