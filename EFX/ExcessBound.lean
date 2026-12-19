import EFX.ExcessData
import EFX.TransferOuter

/-! The long-remainder inequality. Comparing the same maximizer at y and w
gives y > 2(d-1) even when w-y = 2. -/
noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Z A B : Finset ι} {Y : Allocation ι}

namespace Probe
variable (T : Probe P q t h w y d)
include T

theorem large (E : P.Event q t h X i j r)
    (rem : y+2 ≤ w) : 2*((P.bidD q t h w : ℝ)-1) < y := by
  have hy := E.bidH_nn y
  have pos := T.price
  have endpt := E.bidD_upper w
  rw [target,Nat.cast_add,Nat.cast_one] at endpt
  rw [target] at pos
  have mul := mul_le_mul_of_nonneg_right
    (show (y : ℝ)+2 ≤ w by exact_mod_cast rem) hy
  have gap := mul_le_mul_of_nonneg_left (E.bidH_ge w T.donor) (Nat.cast_nonneg y (α := ℝ))
  have extra := mul_nonneg (sub_nonneg.mpr (show (y : ℝ) ≤ w by exact_mod_cast T.small))
    (P.surplus_nn q t h d)
  have weak := mul_le_mul_of_nonneg_left pos (Nat.cast_nonneg y (α := ℝ))
  have high := mul_le_mul_of_nonneg_left endpt.le (Nat.cast_nonneg y (α := ℝ))
  have win := congrArg (fun x : ℝ => (w : ℝ) * x) T.wins
  dsimp at win
  linarith only [pos,mul,gap,extra,weak,high,win,ceilGap E]

theorem count_bound (E : P.Event q t h X i j r) (rem : y+2 ≤ w)
    (depth : ell q h a = 0 ∨ ell q h a < P.bidD q t h w) :
    (P.bidD q t h w : ℝ) + ell q h a ≤ y := by
  rcases depth with z|z
  · rw [z,add_zero]
    exact_mod_cast T.order
  have a1 := T.large E rem
  have a2 : 2*P.bidD q t h w < y+2 := by
    exact_mod_cast (show 2*(P.bidD q t h w : ℝ) < y+2 by linarith only [a1])
  unfold ell at z ⊢
  have a3 : ⌈h-((q:ℝ)-a)⌉₊ + q < P.bidD q t h w + ⌈h⌉₊ := by
    exact_mod_cast (show (⌈h-((q:ℝ)-a)⌉₊:ℝ)+q < P.bidD q t h w + (⌈h⌉₊:ℝ) by linarith only [z])
  have a4 : (P.bidD q t h w : ℝ)+⌈h-((q:ℝ)-a)⌉₊+q ≤ y+(⌈h⌉₊:ℝ) := by
    exact_mod_cast (show P.bidD q t h w + ⌈h-((q:ℝ)-a)⌉₊ + q ≤ y+⌈h⌉₊ by omega)
  linarith only [a4]

theorem cap (E : P.Event q t h X i j r) (D : Transfer P q t h X r a l w m)
    (rem : y+2 ≤ w) (depth : ell q h a = 0 ∨ ell q h a < P.bidD q t h w)
    (f : u ∉ P.G) (small : b ≤ w-y) :
    (⌈h⌉₊:ℝ)-q+ell q h a+q*P.rho u + ((b : ℝ)-1)*P.rho u ≤ h+P.surplus q t h u := by
  have le : w ≤ q := by have := D.stock; have := E.bound; omega
  have e := E.bidD_upper w
  rw [target,Nat.cast_add,Nat.cast_one] at e
  have m1 := mul_le_mul_of_nonneg_right (rhoF f)
    (show 0 ≤ (q : ℝ)-w by exact sub_nonneg.mpr (by exact_mod_cast le))
  have m2 := mul_le_mul_of_nonneg_right (rhoF f)
    (show 0 ≤ (w : ℝ)-y-1 by
      have x : (y : ℝ)+2 ≤ w := by exact_mod_cast rem
      linarith only [x])
  have m3 := mul_le_mul_of_nonneg_right
    (show (b : ℝ) ≤ (w : ℝ)-y by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show b+y ≤ w by omega)) (P.rho_pos u).le
  linarith only [m1,m2,m3,e,E.bidH_ge w f,T.count_bound E rem depth]

end Probe

theorem long_guard (M : Mode P q t h X i j r a) (D : Transfer P q t h X r a l w m)
    (gap : (positiveG P q t h X a).card < m) (high : (q:ℝ)+1 ≤ h+a)
    (_u : ∀ v ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho v)+P.surplus q t h v)
    (probe : Probe P q t h w y d) (long : m < w-y)
    (_ready : (q:ℝ)+t<h ∨ ∀ v ∈ P.G, X v = some false → P.rho v ≤ ⌈h-((q:ℝ)-a)⌉₊)
    (depth : ell q h a = 0 ∨ ell q h a < P.bidD q t h w) :
    ∀ u ∉ P.G, ∀ v ∈ P.G, X v ≠ none → ∀ b ≤ w-y, Safe P u (h+P.surplus q t h u)
      (ab (height P q t h X a v) (bcount P q X v+b)) := by
  intro u f v g ne b small
  have pay := probe.cap M.toEvent D (by omega) depth f small
  have orig : (height P q t h X a v : ℝ) + (bcount P q X v : ℝ)*P.rho u ≤
      (⌈h⌉₊:ℝ)-q+ell q h a+q*P.rho u := by
    by_cases p : 0 < height P q t h X a v
    · exact Released.full_price M.toEvent M.support f g ne p
    rw [Nat.eq_zero_of_not_pos p,Nat.cast_zero,ell]
    have b0 : (bcount P q X v : ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast (b_bounds g ne q).2
    linarith only [mul_le_mul_of_nonneg_right b0 (P.rho_pos u).le,
      Nat.le_ceil (h-((q:ℝ)-a)),high,rhoF f]
  apply ab_safe
  · intro _
    rw [Nat.cast_add]
    linarith only [orig,pay,rhoF f]
  rw [Nat.cast_add]
  linarith only [orig,pay]

end EFX.Board.Selection.Excess
