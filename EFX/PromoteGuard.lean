import EFX.PromoteData
import EFX.ExcessBound

/-! In the promoted long case the initial C positions do not need to
receive a B. The original deficit already controls all later full layers. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}

namespace Selection.Excess
variable {k saved bonus : ℕ} {v : ι}

theorem Probe.layer_room (T : Probe P q t h w y d) (E : P.Event q t h X i j r)
    (rem : m < w-y) (mp : 0 < m)
    (price : 2*ell q h a+2 ≤ (P.bidD q t h w : ℝ)+m)
    (room : 2*k ≤ w-y) :
    ell q h a + k + (P.bidD q t h w : ℝ) + 1 ≤ w := by
  have large := T.large E (by omega)
  have dy := T.order
  have ty : 2*P.bidD q t h w < y+2 := by
    exact_mod_cast (show 2*(P.bidD q t h w : ℝ) < y+2 by linarith only [large])
  have gap : 3*P.bidD q t h w + m + 2*k ≤ 2*w := by omega
  have cast : 3*(P.bidD q t h w : ℝ) + m + 2*k ≤ 2*w := by exact_mod_cast gap
  linarith only [price,cast]

theorem full_cap (E : P.Event q t h X i j r) (wq : w ≤ q) (f : u ∉ P.G)
    (room : ell q h a + k + (P.bidD q t h w : ℝ) + 1 ≤ w) :
    (⌈h⌉₊ : ℝ)-q+ell q h a+q*P.rho u + (k:ℝ)*P.rho u ≤ h+P.surplus q t h u := by
  have peak := E.bidD_upper w
  rw [target,Nat.cast_add,Nat.cast_one] at peak
  have growth := mul_le_mul_of_nonneg_right (rhoF f)
    (show 0 ≤ (q : ℝ)-w by exact sub_nonneg.mpr (by exact_mod_cast wq))
  have inc := mul_le_mul_of_nonneg_left (rhoF f) (Nat.cast_nonneg k (α := ℝ))
  linarith only [peak,growth,inc,room,E.bidH_ge w f]

theorem bare_cap (E : P.Event q t h X i j r) (wq : w ≤ q) (f : u ∉ P.G)
    (above : (q:ℝ) < h) (room : k+P.bidD q t h w+1 ≤ w) :
    Safe P u (h+P.surplus q t h u) (ab 0 (q+1+(k+1))) := by
  have peak := E.bidD_upper w
  rw [target,Nat.cast_add,Nat.cast_one] at peak
  have growth := mul_le_mul_of_nonneg_right (rhoF f)
    (show 0 ≤ (q : ℝ)-w by exact sub_nonneg.mpr (by exact_mod_cast wq))
  have inc := mul_le_mul_of_nonneg_left (rhoF f)
    (show 0 ≤ (k:ℝ)+1 by positivity)
  have high : q < ⌈h⌉₊ := by exact_mod_cast above.trans_le (Nat.le_ceil h)
  have high' : (q:ℝ)+1 ≤ ↑⌈h⌉₊ := by exact_mod_cast high
  have rr : (k:ℝ)+P.bidD q t h w+1 ≤ w := by exact_mod_cast room
  apply ab_safe
  · omega
  push_cast
  linarith only [peak,growth,inc,rr,E.bidH_ge w f,high']

end Selection.Excess
end EFX.Board
