import EFX.BonusPlans
import EFX.CommonCost
import EFX.CommonFinish

noncomputable section
namespace EFX.Board.Bonus
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h p y : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {N W C V Z O : Finset ι} {α S : ι → ℝ}

namespace Plan
variable (L : Plan P q h C V W α S)
include L

theorem increase (j : ι) :
    0 ≤ (h-q)*((flag V j : ℝ) + flag W j) + α j :=
  add_nonneg (mul_nonneg (by linarith only [L.height]) (by positivity)) (L.price j)

theorem cprice (j : ι) (c : j ∈ C) : h ≤ bill P q h C V W α j := by
  rw [bill,if_pos c,add_assoc]
  exact le_add_of_nonneg_right (L.increase j)

theorem fprice (j : ι) (f : j ∈ P.Gᶜ \ C) : 0 ≤ bill P q h C V W α j := by
  obtain ⟨ng,c⟩ := Finset.mem_sdiff.mp f
  rw [bill,if_neg c,if_neg (Finset.mem_compl.mp ng),zero_add]
  exact L.increase j

theorem gprice (j : ι) (g : j ∈ P.G \ C) : (q : ℝ) ≤ bill P q h C V W α j := by
  obtain ⟨g,c⟩ := Finset.mem_sdiff.mp g
  rw [bill,if_neg c,if_pos g,add_assoc]
  exact le_add_of_nonneg_right (L.increase j)

theorem vprice (j : ι) (a : j ∈ (P.G \ C) ∩ (V ∪ W)) : h ≤ bill P q h C V W α j := by
  obtain ⟨g,v⟩ := Finset.mem_inter.mp a
  obtain ⟨g,c⟩ := Finset.mem_sdiff.mp g
  have inc : (1 : ℝ) ≤ (flag V j : ℝ) + flag W j := by
    rcases Finset.mem_union.mp v with v|w
    · have val : (flag V j : ℝ) = 1 := by simp [flag,v]
      rw [val]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · have val : (flag W j : ℝ) = 1 := by simp [flag,w]
      rw [val]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [bill,if_neg c,if_pos g]
  linarith only [le_mul_of_one_le_right (show 0 ≤ h-q by linarith only [L.height]) inc,L.price j]

theorem solve [Nonempty ι] (E : P.Event q t h X i j r)
    (f : P.Gᶜ \ C = P.Gᶜ \ owners X)
    (prom : (uppers X).card ≤ ((P.G \ C) ∩ (V ∪ W)).card)
    (counted : V.card + W.card = (uppers X).card + z)
    (rs : r = n*P.G.card + z)
    (budget : P.originalCost q t h X + n*P.Gᶜ.card ≤ P.s 0) : Solvable P.v P.s := by
  have g : (P.G \ C).card = (P.G \ owners X).card := by
    have old := P.partition (owners X)
    have new := P.partition C
    rw [f,L.copies] at new
    rw [← c_count,E.copies] at old
    omega
  refine L.menu.solve n ?_ ?_
  · rw [sum_count,g,E.stock]
    omega
  · have b := E.cost_of_promotions g (congrArg Finset.card f) Finset.inter_subset_left prom
      L.cprice L.fprice L.gprice L.vprice
    exact le_trans (Nat.add_le_add_right b _) budget

end Plan
end EFX.Board.Bonus

namespace EFX.Board
open Bonus
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Board ι}
variable {q r n z : ℕ} {t h p y : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {N W C O : Finset ι}

/-- Complete EFX from the first bonus quota, including any number of later full layers. -/
theorem Event.primary_bonus (E : P.Event q t h X i j r)
    (height : (q : ℝ)+1 ≤ h) (hard : h-q < t)
    (active : N = P.G.filter (fun b => h-q < P.R b))
    (quota : Quota.Priced N (fun b => P.R b - (h-q)) (P.shift q h) W C p y)
    (wc : W.card = (uppers X).card + z) (cc : C.card = (N ∩ owners X).card)
    (py : y ≤ p) (many : (uppers X).card ≤ (W \ C).card)
    (rs : r = n*P.G.card + z)
    (budget : P.originalCost q t h X + n*P.Gᶜ.card ≤ P.s 0) : Solvable P.v P.s := by
  obtain ⟨_,_,_,_,_,L,f,m,b,_⟩ := primary_plan E.book height hard active quota wc cc py many
  exact L.solve E f m b rs budget

/-- Complete EFX from the complementary bonus quota. -/
theorem Event.secondary_bonus (E : P.Event q t h X i j r)
    (height : (q : ℝ)+1 ≤ h) (hard : h-q < t)
    (active : N = P.G.filter (fun b => h-q < P.R b))
    (quota : Quota.Priced N (fun b => P.R b - (h-q))
      (fun b => P.R b - (h-q) - P.shift q h b) W O p y)
    (wc : W.card + (N \ (N ∩ owners X)).card = (uppers X).card + z)
    (cc : O.card = (N \ (N ∩ owners X)).card) (py : y ≤ p)
    (rs : r = n*P.G.card + z)
    (budget : P.originalCost q t h X + n*P.Gᶜ.card ≤ P.s 0) : Solvable P.v P.s := by
  obtain ⟨_,_,_,_,_,L,f,m,b,_⟩ := secondary_plan E.book height hard active quota wc cc py
  exact L.solve E f m b rs budget

end EFX.Board
