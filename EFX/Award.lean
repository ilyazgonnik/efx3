import EFX.BookPrice

/-! A new role containing one C and z copies of B. The largest offer comes
either from a C owner or from an upper G position. -/
noncomputable section
namespace EFX.Board
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

def offer (P : Board ι) (q : ℕ) (t h : ℝ) (z : ℕ) (l : ι) :=
  P.K l + (z : ℝ)*P.R l - h - P.surplus q t h l

structure Award (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i l : ι) (z : ℕ) : Prop where
  win : X i = none
  inside : l ∈ P.G
  kind : X l = none ∨ (X l = some true ∧ P.allowed q t h i (some true))
  strong : 1 ≤ P.K l
  bid : (z : ℝ)*t < P.offer q t h z l
  maximal : ∀ a, P.offer q t h z a ≤ P.offer q t h z l

omit [DecidableEq ι] in
theorem offer_le (P : Board ι) (q : ℕ) (t h : ℝ) (z : ℕ) (l : ι) :
    P.offer q t h z l ≤ (z : ℝ)*P.R l := by
  unfold offer
  linarith only [P.surplusC q t h l]

namespace Event
variable (E : P.Event q t h X i j r)
include E

theorem trade : P.allowed q t h i (some true) := by
  rw [allowed,P.upper_active i E.strict.le]
  refine ⟨?_,E.strict.le,E.inside⟩
  unfold baseScore
  linarith only [E.marginal]

theorem auction {z : ℕ} (zp : 0 < z) (zq : z ≤ q) : ∃ l, P.Award q t h X i l z := by
  have nz : (0 : ℝ) < z := by exact_mod_cast zp
  have ok := E.choice i
  rw [E.winner] at ok
  have eq : P.offer q t h z i = (z : ℝ) * P.R i := by
    rw [offer,title_eq ok]; ring
  obtain ⟨l,_,best⟩ := Finset.exists_max_image Finset.univ (P.offer q t h z)
    ⟨i,Finset.mem_univ _⟩
  have b (x : ι) := best x (Finset.mem_univ _)
  have hi : (z : ℝ) * t < P.offer q t h z l := by
    apply lt_of_lt_of_le _ (b i)
    rw [eq]; exact mul_lt_mul_of_pos_left E.strict nz
  have large := (mul_lt_mul_iff_right₀ nz).mp (hi.trans_le (P.offer_le q t h z l))
  have gl : l ∈ P.G := by
    by_contra out
    rw [P.outside out] at large
    exact (not_lt.mpr E.premium) large
  have lower := mul_le_mul_of_nonneg_right (show (z : ℝ) ≤ q by exact_mod_cast zq)
    (sub_nonneg.mpr (P.one_R l))
  have pay : 1 ≤ P.K l := by
    have jt := mul_le_mul_of_nonneg_left E.premium nz.le
    unfold offer at hi
    linarith only [hi,lower,P.surplusB q t h l,jt,E.floor,P.unit]
  refine ⟨l,E.winner,gl,?_,pay,hi,b⟩
  have cl := E.choice l
  cases e : X l with
  | none => exact Or.inl rfl
  | some w =>
    cases w with
    | false =>
      rw [e,allowed] at cl
      exact ((not_le.mpr large) cl.2).elim
    | true => exact Or.inr ⟨rfl,E.trade⟩

end Event
end EFX.Board
