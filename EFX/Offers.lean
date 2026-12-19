import EFX.Residual
import EFX.Jump

/-!
The three roles at one premium, measured in units of A.
The score uses the actual value of C. This keeps a row with C below A
out of the winning set even at price one.
-/
noncomputable section
namespace EFX
open Dense Sweep

structure Board (ι : Type) [Fintype ι] where
  v : Values ι
  s : Bundle
  G : Finset ι
  d : ℕ
  pos : Positive v
  group : ∀ i ∈ G, v i 0 ≤ v i 1
  other : ∀ i ∉ G, v i 1 ≤ v i 0
  depth : 1 ≤ d
  copies : 0 < s 2
  small : s 2 < Fintype.card ι

namespace Board
variable {ι : Type} [Fintype ι] (P : Board ι)

def R (i : ι) := big P.v 0 1 i / P.v i 0
def K (i : ι) := P.v i 2 / P.v i 0
def baseScore (q : ℕ) (i : ι) := P.K i - (q : ℝ) * (P.R i - 1)
def score (q : ℕ) (t : ℝ) (i : ι) :=
  min (P.baseScore q i) (P.baseScore q i - P.R i + t)

theorem Rc (i : ι) : P.R i * P.v i 0 = big P.v 0 1 i :=
  div_mul_cancel₀ _ (P.pos i 0).ne'
theorem Kc (i : ι) : P.K i * P.v i 0 = P.v i 2 :=
  div_mul_cancel₀ _ (P.pos i 0).ne'
theorem one_R (i : ι) : 1 ≤ P.R i := by
  rw [R,le_div_iff₀ (P.pos i 0),one_mul]
  exact le_max_left _ _
theorem outside {i : ι} (notG : i ∉ P.G) : P.R i = 1 := by
  rw [R,big,max_eq_left (P.other i notG),div_self (P.pos i 0).ne']
theorem unit : (1 : ℝ) ≤ P.d := by exact_mod_cast P.depth

def allowed (q : ℕ) (t h : ℝ) (i : ι) : Jump.Pick → Prop
  | none => h ≤ P.score q t i
  | some false => P.score q t i ≤ h ∧ P.R i ≤ t
  | some true => P.score q t i ≤ h ∧ t ≤ P.R i ∧ i ∈ P.G

def owners (X : ι → Jump.Pick) : Finset ι := Finset.univ.filter fun i => X i = none
def uppers (X : ι → Jump.Pick) : Finset ι := Finset.univ.filter fun i => X i = some true

@[simp] theorem mem_owners (X : ι → Jump.Pick) (i : ι) : i ∈ owners X ↔ X i = none := by
  simp [owners]
@[simp] theorem mem_uppers (X : ι → Jump.Pick) (i : ι) : i ∈ uppers X ↔ X i = some true := by
  simp [uppers]

variable {P} {q : ℕ} {t h : ℝ} {X : ι → Jump.Pick}

theorem c_count (X : ι → Jump.Pick) : Jump.C X = (owners X).card := by
  classical
  unfold Jump.C Jump.total
  rw [← sum_flag]
  apply Finset.sum_congr rfl
  intro i _
  cases e : X i <;> simp [flag,Jump.c,e]

variable [DecidableEq ι]
theorem b_count (ok : ∀ i, P.allowed q t h i (X i)) :
    Jump.B P.G q X = q * (P.G \ owners X).card + (uppers X).card := by
  unfold Jump.B Jump.total
  rw [← sum_flag,← sum_flag,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := ok i
  rcases e : X i with _|z
  · simp [Jump.b,flag,e]
  · cases z
    · by_cases hg : i ∈ P.G <;> simp [Jump.b,flag,e,hg]
    · rw [e,allowed] at hi
      simp [Jump.b,flag,e,hi.2.2]

omit [DecidableEq ι] in
theorem low_high (P : Board ι) (q : ℕ) (t : ℝ) (i : ι) :
    high P.v 0 1 q t i - low P.v 0 1 q i = (P.R i - t) * P.v i 0 := by
  unfold high low
  rw [sub_mul,P.Rc]
  ring

omit [DecidableEq ι] in
theorem margins (P : Board ι) (q : ℕ) (t h : ℝ) (i : ι) :
    (P.baseScore q i - h) * P.v i 0 = P.v i 2 - h * P.v i 0 - low P.v 0 1 q i ∧
    (P.baseScore q i - P.R i + t - h) * P.v i 0 =
      P.v i 2 - h * P.v i 0 - high P.v 0 1 q t i := by
  have m : (P.baseScore q i - h) * P.v i 0 = P.v i 2 - h * P.v i 0 - low P.v 0 1 q i := by
    unfold baseScore low
    rw [sub_mul,sub_mul,mul_assoc,sub_mul,P.Kc,P.Rc]
    ring
  refine ⟨m,?_⟩
  rw [show P.baseScore q i - P.R i + t - h = P.baseScore q i - h - (P.R i - t) by ring,
    sub_mul,m,← P.low_high]
  ring

omit [DecidableEq ι] in
theorem win (hd : (P.d : ℝ) ≤ h) {i : ι} (hi : h ≤ P.score q t i) :
    P.v i 0 ≤ P.v i 2 ∧
    max (low P.v 0 1 q i) (high P.v 0 1 q t i) ≤ title P.v 0 2 h i := by
  obtain ⟨hl,hu⟩ := le_min_iff.mp hi
  have hw : 1 ≤ P.K i := by
    have hp := mul_nonneg (Nat.cast_nonneg q (α := ℝ)) (sub_nonneg.mpr (P.one_R i))
    unfold baseScore at hl
    linarith only [hp,hl,hd,P.unit]
  have key : P.v i 0 ≤ P.v i 2 := by
    simpa [K,le_div_iff₀ (P.pos i 0)] using hw
  have l := mul_nonneg (sub_nonneg.mpr hl) (P.pos i 0).le
  have u := mul_nonneg (sub_nonneg.mpr hu) (P.pos i 0).le
  rw [(P.margins q t h i).1] at l
  rw [(P.margins q t h i).2] at u
  rw [title,max_eq_right key]
  exact ⟨key,max_le (sub_nonneg.mp l) (sub_nonneg.mp u)⟩

omit [DecidableEq ι] in
theorem lose (hd : (P.d : ℝ) ≤ h) {i : ι} (hi : P.score q t i ≤ h) :
    title P.v 0 2 h i ≤ max (low P.v 0 1 q i) (high P.v 0 1 q t i) := by
  have hl : 0 ≤ low P.v 0 1 q i :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg q))
  unfold title
  by_cases hC : P.v i 0 ≤ P.v i 2
  · rw [max_eq_right hC]
    rcases min_le_iff.mp hi with l|u
    · have e := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) (P.pos i 0).le
      rw [(P.margins q t h i).1] at e
      exact (sub_nonpos.mp e).trans (le_max_left _ _)
    · have e := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) (P.pos i 0).le
      rw [(P.margins q t h i).2] at e
      exact (sub_nonpos.mp e).trans (le_max_right _ _)
  · rw [max_eq_left (le_of_not_ge hC)]
    exact (sub_nonpos.mpr (le_mul_of_one_le_left (P.pos i 0).le (P.unit.trans hd))).trans
      (hl.trans (le_max_left _ _))

theorem support (hq : q ≤ P.d) (hd : (P.d : ℝ) ≤ h)
    (ok : ∀ i, P.allowed q t h i (X i)) (quota : Jump.C X = P.s 2)
    (exactB : Jump.B P.G q X = P.s 1) :
    Hit P.v P.s 0 1 2 P.G (owners X) (uppers X) q t h := by
  refine ⟨names_of_distinct (by decide) (by decide) (by decide),P.pos,P.group,P.other,
    le_trans (by exact_mod_cast hq) hd,?_,?_,exactB.symm.trans (b_count ok),
    quota.symm.trans (c_count X),?_,?_,?_⟩
  · intro i hi
    have e := ok i
    rw [(mem_owners X i).mp hi,allowed] at e
    exact (win hd e).1
  · intro i hi
    have e := ok i
    rw [(mem_uppers X i).mp hi,allowed] at e
    exact Finset.mem_sdiff.mpr ⟨e.2.2,by simp [(mem_uppers X i).mp hi]⟩
  · intro i hi
    have e := ok i
    rw [(mem_owners X i).mp hi,allowed] at e
    exact (win hd e).2
  · intro i hi
    have e := ok i
    rw [(mem_uppers X i).mp hi,allowed] at e
    have rel := mul_nonneg (sub_nonneg.mpr e.2.1) (P.pos i 0).le
    rw [← P.low_high] at rel
    exact max_le (sub_nonneg.mp rel) ((lose hd e.1).trans (max_eq_right (sub_nonneg.mp rel)).le)
  · intro i hi hu
    have e := ok i
    have f : X i = some false := by
      simp only [mem_owners,mem_uppers] at hi hu
      cases h' : X i with
      | none => exact (hi h').elim
      | some z => cases z; rfl; exact (hu h').elim
    rw [f,allowed] at e
    have rel := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e.2) (P.pos i 0).le
    rw [← P.low_high] at rel
    exact max_le (sub_nonpos.mp rel) ((lose hd e.1).trans (max_eq_left (sub_nonpos.mp rel)).le)

theorem solves [Nonempty ι] (hq : q ≤ P.d) (hd : (P.d : ℝ) ≤ h)
    (ok : ∀ i, P.allowed q t h i (X i)) (quota : Jump.C X = P.s 2)
    (exactB : Jump.B P.G q X = P.s 1) : Solvable P.v P.s :=
  (support hq hd ok quota exactB).solvable P.small

end Board
end EFX
