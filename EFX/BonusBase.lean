import EFX.CommonMenu
import EFX.JumpMenu

/-!
Physical accounting for the two bonus menus. V is the cohort that receives
an extra B before the W increment. C records all current owners of C.
The raw value of C suffices during pricing. The estimate for a mixed role
lets us raise any observer's K below one when applying CommonMenu.
-/
noncomputable section
namespace EFX.Board.Bonus
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h p y : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {N W C V Z O : Finset ι} {α S : ι → ℝ}

def count (P : Board ι) (q : ℕ) (C V W : Finset ι) (j : ι) :=
  q * flag (P.G \ C) j + flag V j + flag W j

def bill (P : Board ι) (q : ℕ) (h : ℝ) (C V W : Finset ι) (α : ι → ℝ) (j : ι) :=
  (if j ∈ C then h else if j ∈ P.G then (q : ℝ) else 0) +
    (h - q)*((flag V j : ℝ) + flag W j) + α j

def netValue (P : Board ι) (q : ℕ) (h : ℝ) (C V W : Finset ι) (α : ι → ℝ) (i j : ι) :=
  (count P q C V W j : ℝ)*P.R i + (flag C j : ℝ)*P.K i - bill P q h C V W α j

structure Plan (P : Board ι) (q : ℕ) (h : ℝ) (C V W : Finset ι) (α S : ι → ℝ) : Prop where
  depth : 1 ≤ q
  height : (q : ℝ)+1 ≤ h
  first : V ⊆ P.G \ C
  second : W ⊆ P.G
  price : ∀ j, 0 ≤ α j
  copies : C.card = P.s 2
  own : ∀ i, netValue P q h C V W α i i = S i
  demand : ∀ i j, netValue P q h C V W α i j ≤ S i
  lower : ∀ i, (q : ℝ)*(P.R i-1) ≤ S i
  title : ∀ i, P.K i - h ≤ S i
  upper : ∀ j ∈ V, ∀ i, ((q : ℝ)+1)*P.R i ≤ h + S i

namespace Plan
variable (L : Plan P q h C V W α S)
include L

theorem weak (i j : ι) (cj : j ∈ C) :
    (count P q C V W j : ℝ)*P.R i + 1 ≤ bill P q h C V W α j + S i := by
  have nv : j ∉ V := fun v => (Finset.mem_sdiff.mp (L.first v)).2 cj
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast L.depth
  have a := le_mul_of_one_le_left (sub_nonneg.mpr (P.one_R i)) q1
  have b := L.lower i
  have d := L.height
  have e := L.price j
  by_cases w : j ∈ W <;> simp [count,bill,flag,cj,nv,w] <;>
    linarith only [a,b,d,e,q1,P.one_R i]

theorem accurate (j : ι) (cj : j ∈ C) : 1 ≤ P.K j := by
  have e := L.own j
  simp only [netValue,flag,if_pos cj,Nat.cast_one,one_mul] at e
  linarith only [e,L.weak j j cj]

theorem menu : P.CommonMenu q h (count P q C V W) C (bill P q h C V W α) S := by
  refine ⟨L.depth,?_,?_,?_,L.copies,L.accurate,?_,?_,?_,?_,?_⟩
  · intro j ng
    have nv : j ∉ V := fun v => ng (Finset.mem_sdiff.mp (L.first v)).1
    have nw : j ∉ W := fun w => ng (L.second w)
    simp [count,flag,ng,nv,nw]
  · intro j _
    have a := Nat.mul_le_mul_left q (flag_le (P.G \ C) j)
    rw [Nat.mul_one] at a
    have b := flag_le V j
    have d := flag_le W j
    unfold count
    omega
  · intro j cj
    have nv : j ∉ V := fun v => (Finset.mem_sdiff.mp (L.first v)).2 cj
    simpa [count,flag,cj,nv] using flag_le W j
  · intro i
    have own := sub_eq_iff_eq_add.mp (L.own i)
    rw [add_comm (S i)] at own
    by_cases c : i ∈ C
    · rw [max_eq_right (L.accurate i c)]
      exact own
    simpa only [flag,if_neg c,Nat.cast_zero,zero_mul] using own
  · intro i j
    have bound := sub_le_iff_le_add.mp (L.demand i j)
    rw [add_comm (S i)] at bound
    by_cases c : j ∈ C
    · rcases le_total 1 (P.K i) with ki|ki
      · rw [max_eq_right ki]
        exact bound
      rw [max_eq_left ki]
      simpa [flag,c] using L.weak i j c
    simpa only [flag,if_neg c,Nat.cast_zero,zero_mul] using bound
  · intro i
    linarith only [L.lower i,L.height]
  · intro i
    refine max_le ?_ (by linarith only [L.title i])
    have a : 0 ≤ S i := (mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr (P.one_R i))).trans
      (L.lower i)
    linarith only [L.height,a,Nat.cast_nonneg (α := ℝ) q]
  · intro j e
    apply L.upper j
    by_contra nv
    have bound : count P q C V W j ≤ q + 1 := by
      have a := Nat.mul_le_mul_left q (flag_le (P.G \ C) j)
      rw [Nat.mul_one] at a
      have zero : flag V j = 0 := by simp [flag,nv]
      unfold count
      have := flag_le W j
      omega
    omega

end Plan
end EFX.Board.Bonus
