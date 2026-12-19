import EFX.DepthChoice
import EFX.LexFill

/-! Geometry of a two-depth seed, with all prices in A units. -/
noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)

def ownersAt (Z T : Finset ι) := (Z \ P.G) ∪ T
def units (u ν : ℕ) (U T : Finset ι) (j : ι) :=
  if j ∈ P.G then u - (P.d + ν) * flag T j + flag U j else 0
def core (Z : Finset ι) (u ν : ℕ) (U T : Finset ι) (j : ι) :=
  parcel (P.units u ν U T j) 1 + parcel (flag (P.ownersAt Z T) j) 2
def start (Z : Finset ι) (u ν : ℕ) (j : ι) :=
  if j ∈ P.G then 0 else if j ∈ Z then u - P.d else u + 1 - ν
def quote (Z : Finset ι) (u ν : ℕ) (π : ι → ℝ) (j : ι) :=
  if j ∈ P.G then (u : ℝ) + π j else if j ∈ Z then (P.d : ℝ) + ν else 0
def order (Z : Finset ι) (ν : ℕ) (j : ι) : ℕ :=
  if j ∈ P.G then 2 else if j ∈ Z then 1-ν else ν
def Cval (i : ι) := max 1 (P.K i)
def cost (Z : Finset ι) (u ν : ℕ) (U T : Finset ι) (i j : ι) :=
  (P.units u ν U T j : ℝ) * P.R i + (flag (P.ownersAt Z T) j : ℝ) * P.Cval i

variable {P} {Z U T : Finset ι} {u ν : ℕ} {π : ι → ℝ}
namespace Plan
variable (H : P.Plan Z u ν U T π) {i j : ι}
include H

omit H in
theorem inG (_H : P.Plan Z u ν U T π) (g : j ∈ P.G) : j ∈ P.ownersAt Z T ↔ j ∈ T := by simp [ownersAt,g]
theorem outG (g : j ∉ P.G) : j ∈ P.ownersAt Z T ↔ j ∈ Z := by
  have t : j ∉ T := fun m => g (H.price.titles m)
  simp [ownersAt,g,t]

theorem price_low (g : j ∈ P.G) (out : j ∉ T) :
    (P.units u ν U T j : ℝ) - 1 + ν ≤ P.quote Z u ν π j := by
  have a : (ν : ℝ) ≤ 1 := by exact_mod_cast H.price.unit
  rw [quote,if_pos g,units,if_pos g,show flag T j = 0 from if_neg out,
    Nat.mul_zero,Nat.sub_zero,Nat.cast_add]
  by_cases m : j ∈ U
  · rw [show flag U j = 1 from if_pos m,Nat.cast_one]
    linarith only [H.price.ordinary j m out]
  · rw [show flag U j = 0 from if_neg m,Nat.cast_zero]
    linarith only [a,H.price.nn j g]

theorem price_high (g : j ∈ P.G) (m : j ∈ T) :
    (P.units u ν U T j : ℝ) + P.d ≤ P.quote Z u ν π j := by
  rw [quote,if_pos g,units,if_pos g,show flag T j = 1 from if_pos m,Nat.mul_one,
    Nat.cast_add,Nat.cast_sub H.depth,Nat.cast_add]
  by_cases w : j ∈ U
  · rw [show flag U j = 1 from if_pos w,Nat.cast_one]
    linarith only [H.price.title j w m]
  · rw [show flag U j = 0 from if_neg w,Nat.cast_zero]
    linarith only [Nat.cast_nonneg ν (α := ℝ),H.price.nn j g]

theorem costF (i : ι) (g : j ∉ P.G) :
    P.cost Z u ν U T i j = if j ∈ Z then P.Cval i else 0 := by
  simp [cost,units,g,flag,H.outG g]

omit H in
theorem count_ordinary (_H : P.Plan Z u ν U T π) (g : j ∈ P.G) (out : j ∉ T) :
    P.units u ν U T j = u + flag U j := by
  simp [units,g,flag,out]

omit H in
theorem count_title (_H : P.Plan Z u ν U T π) (g : j ∈ P.G) (m : j ∈ T) :
    P.units u ν U T j = u - (P.d+ν) + flag U j := by
  simp [units,g,flag,m]

theorem costG (i : ι) (g : j ∈ P.G) :
    P.cost Z u ν U T i j = (u : ℝ) * P.R i + (if j ∈ U then P.R i else 0) +
        (if j ∈ T then P.Cval i - ((P.d : ℝ) + ν) * P.R i else 0) := by
  unfold cost
  by_cases m : j ∈ T
  · rw [H.count_title g m,Nat.cast_add,Nat.cast_sub H.depth,Nat.cast_add]
    by_cases a : j ∈ U <;> simp [flag,H.inG g,m,a] <;> ring
  · rw [H.count_ordinary g m,Nat.cast_add]
    by_cases a : j ∈ U <;> simp [flag,H.inG g,m,a]
    ring

theorem c_own (hi : i ∈ T) : P.Cval i = P.K i := by
  have lim := H.price.eligible hi
  exact max_eq_right ((P.depth_bound i).trans (sub_nonneg.mp lim))

theorem selfG (g : i ∈ P.G) :
    P.cost Z u ν U T i i =
    (u : ℝ)*P.R i + P.netAt ν U T π i i + π i := by
  rw [H.costG i g,netAt,gap]
  by_cases m : i ∈ T
  · rw [if_pos m,if_pos m,H.c_own m]
    ring
  · simp only [if_neg m]
    ring

theorem bothG (g : i ∈ P.G) :
    (u : ℝ)*P.R i + π i ≤ P.cost Z u ν U T i i ∧
    ((u : ℝ)-P.d-ν)*P.R i + P.Cval i + π i ≤ P.cost Z u ν U T i i := by
  have e := H.price.floor i g
  obtain ⟨lo,hi⟩ := max_le_iff.mp e
  unfold gap at hi
  have t : (P.d : ℝ)*P.R i ≤ ((P.d : ℝ)+ν)*P.R i :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (zero_le_one.trans (P.one_R i))
  rw [H.selfG g]
  refine ⟨by linarith only [lo],?_⟩
  rcases le_total 1 (P.K i) with h|h
  · rw [Cval,max_eq_right h]
    linarith only [hi]
  · rw [Cval,max_eq_left h]
    linarith only [t,P.depth_bound i,lo]

theorem compareG (g : i ∈ P.G) (jg : j ∈ P.G) :
    P.cost Z u ν U T i j - π j ≤ P.cost Z u ν U T i i - π i := by
  have a := H.price.support i g j jg
  have b := (H.bothG g).1
  have c := H.price.nn j jg
  rw [H.costG i jg]
  by_cases m : j ∈ T
  · rw [if_pos m]
    rcases le_total 1 (P.K i) with h|h
    · rw [Cval,max_eq_right h,H.selfG g]
      rw [netAt,if_pos m,gap] at a
      linarith only [a]
    · rw [Cval,max_eq_left h]
      have d1 := P.depth_bound i
      have non := zero_le_one.trans (P.one_R i)
      have dp := mul_nonneg (Nat.cast_nonneg ν (α := ℝ)) non
      by_cases w : j ∈ U
      · rw [if_pos w]
        have dd : (1 : ℝ) ≤ P.d := P.unit
        have lim := mul_nonneg (sub_nonneg.mpr dd) non
        have ep := mul_le_mul_of_nonneg_left (P.one_R i) (Nat.cast_nonneg ν (α := ℝ))
        linarith only [lim,ep,H.price.title j w m,b]
      · rw [if_neg w]; linarith only [dp,d1,b,c]
  · rw [if_neg m,H.selfG g]
    rw [netAt,if_neg m] at a
    linarith only [a]

end Plan
end EFX.Board
