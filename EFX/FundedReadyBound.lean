import EFX.SecondData
import EFX.TransferOuter

/-! The old bid and one additional free B layer are compared at the
original depth. A gap of three forces the bidder's ratio below 1/2. -/
noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w z m k l s n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

variable (L : Frame P q t h X i j r a l w b m)
include L

theorem double_depth (sel : Selected P q t h X a b d z)
    (gap : z+3 ≤ w) : 2*b+1 ≤ z := by
  have e : (z:ℝ)+3 ≤ w := by exact_mod_cast gap
  have plus := mul_le_mul_of_nonneg_right e (P.rho_pos d).le
  have cap : 2*P.rho d < 1 := by linarith only [plus,sel.meets,L.F sel.donor]
  have scale := mul_lt_mul_of_pos_left cap (show (0:ℝ) < z by exact_mod_cast sel.positive)
  have less : 2*(b:ℝ) < z := by linarith only [sel.meets,scale,L.net_nn d]
  exact Nat.succ_le_of_lt (by exact_mod_cast less)

theorem guard8 (depth : 2*b+1 ≤ z) (space : z+m+k+2 ≤ w) (f : u ∉ P.G) :
    (b:ℝ)+m+1 + (k:ℝ)*P.rho u ≤ (q:ℝ)*(1-P.rho u)+P.surplus q t h u := by
  have pay := L.F f
  rw [netF _ _ _ _ _ f] at pay
  have wide : 2*(b:ℝ)+m+k+3 ≤ w := by exact_mod_cast (show 2*b+m+k+3 ≤ w by omega)
  have x : 0 ≤ (q:ℝ)-w+1 := by
    have lim : (w:ℝ) ≤ q := by exact_mod_cast L.width
    linarith
  have dec := mul_le_mul_of_nonneg_left (rhoF f) x
  have step := mul_le_mul_of_nonneg_left (rhoF f) (Nat.cast_nonneg k (α:=ℝ))
  linarith only [pay,wide,dec,step]

theorem ordinary_cap (depth : 2*b+1 ≤ z) (space : z+m+k+2 ≤ w)
    (f : u ∉ P.G) (g : v ∈ P.G) (n : X v ≠ none)
    (pos : 0 < height P q t h X a v) (cost : ell q h a ≤ (b:ℝ)+m) :
    (height P q t h X a v : ℝ) + (bcount P q X v : ℝ)*P.rho u + k*P.rho u ≤
      (⌊h⌋₊:ℝ)+P.surplus q t h u := by
  have c := Released.full_price L.toEvent L.first_support f g n pos
  rw [L.full,Nat.cast_succ] at c
  linarith only [c,cost,guard8 L depth space f]

theorem bare_cap (depth : 2*b+1 ≤ z) (space : z+m+k+2 ≤ w)
    (f : u ∉ P.G) (le : s ≤ q+1) :
    (s:ℝ)*P.rho u + k*P.rho u ≤ (⌊h⌋₊:ℝ)+P.surplus q t h u := by
  have step := mul_le_mul_of_nonneg_right (show (s:ℝ) ≤ (q:ℝ)+1 by exact_mod_cast le)
    (P.rho_pos u).le
  linarith only [step,guard8 L depth space f,rhoF f,L.floorR,
    Nat.cast_nonneg m (α:=ℝ),Nat.cast_nonneg b (α:=ℝ)]

omit [DecidableEq ι] L in
theorem ordinary_safe_extra (f : u ∉ P.G)
    (pay : (s:ℝ) + (n:ℝ)*P.rho u + k*P.rho u ≤ (⌊h⌋₊:ℝ)+P.surplus q t h u)
    {e : ℕ} (room : e ≤ k+1) :
    Safe P u ((⌊h⌋₊:ℝ)+P.surplus q t h u) (ab s (n+e)) := by
  have step := mul_le_mul_of_nonneg_right (show (e:ℝ) ≤ (k:ℝ)+1 by exact_mod_cast room)
    (P.rho_pos u).le
  apply ab_safe
  · intro _
    rw [Nat.cast_add]
    linarith only [pay,step,rhoF f]
  rw [Nat.cast_add]
  linarith only [pay,step]

end EFX.Board.Selection.Last
