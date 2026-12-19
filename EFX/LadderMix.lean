import EFX.LadderLag
import EFX.LadderRounds
import EFX.LadderBidder

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


variable {m k n y : ℕ} {J : Finset ι} {b u v : ι} {B : ι → ℕ}
namespace Bidder
variable {L} (U : L.Bidder m b y) (W : L.Rounds b y k n J B)
include U W

theorem guard (pos : 0 < L.omega) (sm : L.startM ≤ m) (f : u ∈ L.pool b) :
    (q : ℝ)*P.rho u ≤ score P u (L.stack b J m u) (B u) ∧
    (m : ℝ)+L.net u ≤ score P u (L.stack b J m u) (B u) := by
  rcases Finset.mem_insert.mp f with e|e
  · subst u
    rw [score,stack,if_pos rfl,Nat.cast_sub (le_trans (Nat.le_succ _) (L.atStart pos sm).1),
      W.donor,Nat.cast_add]
    have g := mul_nonneg (Nat.cast_nonneg n (α := ℝ)) (P.rho_pos b).le
    constructor <;> linarith only [U.bare,U.pays,g]
  rw [L.fzero (L.other_f e),add_zero,score,stack,if_neg (L.other_ne e),Nat.cast_add]
  have cap : (m : ℝ) ≤ m + (Dense.flag J u : ℝ) + B u * P.rho u := by
    linarith only [Nat.cast_nonneg (Dense.flag J u) (α := ℝ),
      mul_nonneg (Nat.cast_nonneg (B u) (α := ℝ)) (P.rho_pos u).le]
  exact ⟨(L.start_bare pos sm (L.other_f e)).trans cap,cap⟩

theorem observer (pos : 0 < L.omega) (sm : L.startM ≤ m) (g : u ∈ P.G)
    (f : v ∈ L.pool b) :
    loss P u (L.stack b J m v) (B v) ≤ (m : ℝ)+L.net u := by
  rw [lossG g]
  have rho := L.inner g
  rcases Finset.mem_insert.mp f with e|e
  · subst v
    rw [stack,if_pos rfl,Nat.cast_sub (le_trans (Nat.le_succ _) (L.atStart pos sm).1),
      W.donor,Nat.cast_add]
    have l : (y : ℝ)+n+1 ≤ r := by exact_mod_cast W.spare
    have le := mul_le_mul_of_nonneg_right l (P.rho_pos u).le
    linarith only [le,L.G g,rho,L.p_eq,L.phase_lt]
  rw [stack,if_neg (L.other_ne e)]
  by_cases j : v ∈ J
  · simp [Dense.flag,j,W.high _ j,L.net_nn u]
  simp only [Dense.flag,if_neg j,add_zero]
  have l : (B v : ℝ) + y ≤ r := by exact_mod_cast W.limit v e
  have le := mul_le_mul_of_nonneg_right l (P.rho_pos u).le
  have ylo : (L.height : ℝ)+1 ≤ y := by exact_mod_cast U.extra
  linarith only [le,L.G g,L.p_eq,L.phase_lt,ylo,
    le_mul_of_one_le_right (Nat.cast_nonneg y (α := ℝ)) rho]

theorem exterior (pos : 0 < L.omega) (sm : L.startM ≤ m) (out : u ∉ P.G)
    (f : v ∈ L.pool b) :
    loss P u (L.stack b J m v) (B v) ≤ (m : ℝ)+L.omega+L.net u := by
  rcases Finset.mem_insert.mp f with e|e
  · subst v
    rw [W.donor,lossF out _ (by have := U.extra; omega : 0 < y+n),stack,if_pos rfl,
      Nat.cast_sub (le_trans (Nat.le_succ _) (L.atStart pos sm).1)]
    have le : ((y+n : ℕ) : ℝ) ≤ r := by exact_mod_cast W.spare.le
    linarith only [L.F out,L.p_eq,mul_le_mul_of_nonneg_right le (P.rho_pos u).le]
  rw [stack,if_neg (L.other_ne e)]
  by_cases j : v ∈ J
  · rw [W.high _ j,loss,if_pos rfl,Nat.cast_add,show Dense.flag J v = 1 from if_pos j,Nat.cast_one]
    linarith only [pos,L.net_nn u]
  rw [show Dense.flag J v = 0 from if_neg j,Nat.add_zero]
  by_cases z : B v = 0
  · rw [z,loss,if_pos rfl]; linarith only [pos,L.net_nn u]
  rw [lossF out _ (Nat.pos_of_ne_zero z)]
  have l : (B v : ℝ)+y ≤ r := by exact_mod_cast W.limit v e
  rcases le_total (P.rho u) L.gamma with e|e
  · have l' : (1 : ℝ) ≤ B v := by exact_mod_cast (Nat.pos_of_ne_zero z : 1 ≤ B v)
    have a := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr l')
    linarith only [a,L.net_nn u,L.gamma_eq,U.mass,L.p_eq,mul_le_mul_of_nonneg_right l L.gpos.le]
  have yhi := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg y)
  linarith only [L.F out,L.p_eq,U.mass,yhi,mul_le_mul_of_nonneg_right l (P.rho_pos u).le]

theorem inside (pos : 0 < L.omega) (sm : L.startM ≤ m) (f : u ∈ L.pool b)
    (fv : v ∈ L.pool b) :
    loss P u (L.stack b J m v) (B v) ≤ score P u (L.stack b J m u) (B u) := by
  have oo := L.pool_out U.out f
  by_cases top : u ∈ J
  · have e := U.exterior W pos sm oo fv
    rw [L.fzero (L.other_f (W.sub top)),add_zero] at e
    rw [score,W.high u top,show L.stack b J m u = m + Dense.flag J u from if_neg (L.other_ne (W.sub top)),Nat.cast_add,
      show Dense.flag J u = 1 from if_pos top,Nat.cast_zero,Nat.cast_one]
    linarith only [e,L.phase_lt]
  have mt := Nat.le_trans (Nat.le_succ _) (L.atStart pos sm).1
  have positive : 0 < y := by have := U.extra; omega
  have low : (m : ℝ) + n*P.rho u ≤ score P u (L.stack b J m u) (B u) := by
    rcases Finset.mem_insert.mp f with g|g
    · subst u
      rw [score,W.donor,Nat.cast_add,stack,if_pos rfl,Nat.cast_sub mt]
      linarith only [U.pays,L.net_nn b]
    rw [score,stack,if_neg (L.other_ne g),show Dense.flag J u = 0 from if_neg top,Nat.add_zero]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (W.low u g top).1) (P.rho_pos u).le)
  have own := (U.guard W pos sm f).2
  rcases Finset.mem_insert.mp fv with g|g
  · subst v
    rw [W.donor,lossF oo _ (by omega : 0 < y+n),stack,if_pos rfl,Nat.cast_sub mt,Nat.cast_add]
    rcases Finset.mem_insert.mp f with e|e
    · subst u
      rw [score,W.donor,Nat.cast_add,stack,if_pos rfl,Nat.cast_sub mt]
      linarith only [P.rho_pos b]
    linarith only [low,U.acceptable _ e]
  rw [stack,if_neg (L.other_ne g)]
  by_cases j : v ∈ J
  · rw [W.high _ j,loss,if_pos rfl,Nat.cast_add,show Dense.flag J v = 1 from if_pos j,
      Nat.cast_one]
    linarith only [own,L.net_nn u]
  rw [show Dense.flag J v = 0 from if_neg j,Nat.add_zero]
  by_cases z : B v = 0
  · rw [z,loss,if_pos rfl]; linarith only [own,L.net_nn u]
  rw [lossF oo _ (Nat.pos_of_ne_zero z)]
  have l : (B v : ℝ) ≤ n+1 := by exact_mod_cast (W.low v g j).2
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith only [l] : (B v : ℝ)-1 ≤ n) (P.rho_pos u).le)) low
end Bidder

end Ladder
end EFX.Board
