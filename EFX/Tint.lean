import EFX.Entry

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

/-- A common scale on which the ordinary roles are integral, but C and
cross-group differences of C have nonzero fractional parts. -/
def Tinted (P : Board ι) : Prop :=
  ∃ A : ℤ, 0 < A ∧ (∀ b, ∃ d : ℤ, P.R b * A = d) ∧
    (∀ b (z : ℤ), P.K b * A ≠ z) ∧
    ∀ b ∈ P.G, ∀ c ∉ P.G, ∀ z : ℤ, (P.K b - P.K c) * A ≠ z

structure Regular (P : Board ι) (q : ℕ) (t h : ℝ) : Prop where
  nonint : ∀ z : ℕ, h ≠ z
  separated : ∀ b ∈ P.G, P.shift q h b ≠ 0
  distinct : ∀ b ∈ P.G, P.R b ≠ t
  upper : h ≠ q+t

theorem Event.regular (E : P.Event q t h X i j r) (T : P.Tinted) :
    P.Regular q t h := by
  obtain ⟨A,_,scaled,one,two⟩ := T
  obtain ⟨d,dd⟩ := scaled i
  refine ⟨?_,?_,?_,?_⟩
  · intro z eq
    apply one j (z*A)
    rw [E.tie,eq]
    push_cast
    rfl
  · intro b bg eq
    obtain ⟨v,vv⟩ := scaled b
    apply two b bg j E.outside ((q:ℤ)*v-q*A)
    unfold shift at eq
    have sub : P.K b - P.K j = q*P.R b-q := by rw [E.tie]; linarith
    rw [sub,sub_mul,mul_assoc,vv]
    push_cast
    rfl
  · intro b _ eq
    obtain ⟨v,vv⟩ := scaled b
    apply two i E.inside j E.outside (((q:ℤ)+1)*d-q*A-v)
    have sub : P.K i - P.K j = ((q:ℝ)+1)*P.R i-q-P.R b := by
      rw [E.marginal,E.tie,eq]; ring
    rw [sub,sub_mul,sub_mul,mul_assoc,dd,vv]
    push_cast
    rfl
  · intro eq
    apply one i (((q:ℤ)+1)*d)
    have ei : P.K i = ((q:ℝ)+1)*P.R i := by rw [E.marginal]; linarith
    rw [ei,mul_assoc,dd]
    push_cast
    rfl

namespace Tint
open Crossing.Return Check
variable {G Z : Finset ι} {U : ℤ} {b k : ι → ℤ} {s : Bundle}
def scale (s : Bundle) : ℤ := 8 * ((s 2 : ℤ)+1)
def tag (G Z : Finset ι) (l : ι) : ℤ :=
  if l ∈ Z then (if l ∈ G then 1 else 2) else (if l ∈ G then -1 else -2)

def tinted (G Z : Finset ι) (s : Bundle) (U : ℤ) (b k : ι → ℤ) :=
  rows (scale s * U) (fun l => scale s * b l)
    (fun l => scale s * k l + tag G Z l)

omit [Fintype ι] in
theorem size_tag (G Z : Finset ι) (l : ι) : -2 ≤ tag G Z l ∧ tag G Z l ≤ 2 := by
  unfold tag
  split_ifs <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem big_scale (s : Bundle) : 8 ≤ scale s := by unfold scale; omega

omit [Fintype ι] [DecidableEq ι] in
theorem scale_pos (s : Bundle) : 0 < scale s := lt_of_lt_of_le (by decide) (big_scale s)

omit [Fintype ι] [DecidableEq ι] in
theorem incongruent (s : Bundle) (z : ℤ) (nz : z ≠ 0) (lo : -4 ≤ z)
    (hi : z ≤ 4) (x y : ℤ) : scale s * x + z ≠ scale s * y := by
  intro eq
  have := big_scale s
  rcases lt_trichotomy x y with h|h|h
  · have m := mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) (scale_pos s).le
    rw [mul_add,mul_one] at m
    omega
  · rw [h] at eq; omega
  · have m := mul_le_mul_of_nonneg_left (show y+1 ≤ x by omega) (scale_pos s).le
    rw [mul_add,mul_one] at m
    omega

omit [Fintype ι] in
theorem scaled_value (x : Bundle) (i : ι) :
    utility (tinted G Z s U b k i) x =
    scale s * utility (rows U b k i) x + x 2 * tag G Z i := by
  simp [utility,tinted,rows]
  ring

omit [Fintype ι] in
theorem comparison (i : ι) {x y : Bundle} (hx : x ≤ s) (hy : y ≤ s)
    (le : value (integralRows (tinted G Z s U b k) i) x ≤
      value (integralRows (tinted G Z s U b k) i) y) :
    value (integralRows (rows U b k) i) x ≤ value (integralRows (rows U b k) i) y := by
  rw [utility_eq,utility_eq,scaled_value,scaled_value] at le
  rw [utility_eq,utility_eq]
  norm_cast at le ⊢
  by_contra h
  have a := mul_le_mul_of_nonneg_left
    (show utility (rows U b k i) y+1 ≤ utility (rows U b k i) x by omega) (scale_pos s).le
  rw [mul_add,mul_one] at a
  have xx : x 2 ≤ s 2 := hx 2
  have yy : y 2 ≤ s 2 := hy 2
  unfold scale tag at *
  split_ifs at le <;> omega

theorem pullback (ok : Solvable (integralRows (tinted G Z s U b k)) s) :
    Solvable (integralRows (rows U b k)) s := by
  obtain ⟨Y,hc,efx⟩ := ok
  refine ⟨Y,hc,?_⟩
  intro u v p hp
  exact comparison u (fun f => (Nat.sub_le _ _).trans (complete_le hc v f))
    (complete_le hc u) (efx u v p hp)

end Tint
end EFX.Board
