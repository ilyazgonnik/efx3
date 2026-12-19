import EFX.BridgeGate

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

namespace Gate
variable {w l : ι} {a b : ℕ} (U : Gate P q t h X i j d r z v w a b)
include U

theorem buyer :
    (q : ℝ)*P.rho w ≤ rate (P.rho w) a z ∧
    q-1 ≤ rate (P.rho w) a z := by
  have low := Nat.le_ceil ((q : ℝ) - P.mixedBid q t h z w)
  rw [← U.height,mixedBid] at low
  unfold rate
  by_cases g : w ∈ P.G
  · rw [← P.rho_in g] at low
    have extra := P.surplusB q t h w
    rw [← P.rho_in g] at extra
    constructor <;> linarith only [low,extra,P.surplus_nn q t h w]
  rw [P.outside g] at low
  have le := mul_nonneg (sub_nonneg.mpr U.toEvent.book.one)
    (sub_nonneg.mpr ((P.rho_le w).trans (P.outside g).le))
  constructor <;> linarith only [low,le,P.surplus_nn q t h w,P.rho_pos w]

theorem pay_F (many : 2 ≤ z) (m : l ∈ F P X) :
    (q : ℝ)*P.rho l ≤ a+(b : ℝ) ∧ Covers (P.rho l) ((a : ℝ)+b) a z := by
  have rle := U.top _ m
  have cap := rle.trans U.toLow.vlt.le
  have eq : (q : ℝ)+1 ≤ (a : ℝ)+z := by exact_mod_cast U.gain many
  have bound := mul_le_mul_of_nonneg_left rle
    (sub_nonneg.mpr (show (1 : ℝ) ≤ z by exact_mod_cast U.left))
  have small := mul_le_of_le_one_right (Nat.cast_nonneg a) cap
  constructor
  · linarith only [mul_le_mul_of_nonneg_right eq (P.rho_pos l).le,bound,U.bmin,small]
  unfold Covers rate
  constructor <;> intro _ <;> linarith only [cap,bound,U.bmin]

theorem nonordinary (m : l ∉ F P X) :
    (q : ℝ)*P.rho l ≤ q+P.surplus q t h l ∧
    Covers (P.rho l) ((q : ℝ)+P.surplus q t h l) a z := by
  constructor
  · linarith only [P.surplusB q t h l,mul_le_mul_of_nonneg_left (P.rho_le l)
      (Nat.cast_nonneg q)]
  unfold Covers rate
  constructor <;> intro _ <;> linarith only [U.sharp m,P.rho_le l,P.one_R l]

end Gate

theorem mono {u p : ℝ} {a b : ℕ} (g : u ≤ p) (h : Covers v u a b) : Covers v p a b :=
  ⟨fun m => (h.1 m).trans g, fun m => (h.2 m).trans g⟩

end EFX.Board.Bridge
