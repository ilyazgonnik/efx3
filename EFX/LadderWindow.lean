import EFX.LadderLayer

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


def startM (_ : P.Ladder q t h X i j r a p d) := ⌊(q : ℝ)-a⌋₊
def base (L : P.Ladder q t h X i j r a p d) (m : ℕ) :=
    L.fset.card*m - L.height
def stage (L : P.Ladder q t h X i j r a p d) (m : ℕ) :=
    L.base m + L.extras m

variable {u v : ι} {m z : ℕ}
include L

theorem phase_lt : L.omega < 1 := by linarith only [L.gpos,L.phase.2]

theorem height_bound (pos : 0 < L.omega) : L.height+1 < r := by
  have n : ((r : ℝ)-1)*L.gamma ≤ (r : ℝ)-1 := mul_le_of_le_one_right L.less.le L.gone
  have e : (L.height : ℝ)+1 < r := by linarith only [pos,n,L.gamma_eq,L.p_eq]
  exact_mod_cast e

theorem begin_le : (L.startM : ℝ) ≤ q-a :=
  Nat.floor_le ((zero_le_one.trans L.first.le).trans L.floorQ)

theorem start_height (pos : 0 < L.omega) (sm : L.startM ≤ m) :
    q - r + L.height + 1 ≤ m := by
  apply le_trans _ sm
  apply Nat.le_floor
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub L.bound,Nat.cast_one]
  linarith only [L.save,L.p_eq,pos]

theorem start_gamma (pos : 0 < L.omega) (sm : L.startM ≤ m) :
    (q : ℝ)*L.gamma ≤ m := by
  have k := Nat.cast_le (α := ℝ) |>.mpr (L.start_height pos sm)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub L.bound,Nat.cast_one] at k
  linarith only [k,L.bounds.2,
    mul_le_of_le_one_right (sub_nonneg.mpr L.atLeast) L.gone]

theorem start_bare (pos : 0 < L.omega) (sm : L.startM ≤ m) (f : u ∈ L.fset) :
    (q : ℝ)*P.rho u ≤ m :=
  (mul_le_mul_of_nonneg_left (L.maximum f) (Nat.cast_nonneg q)).trans (L.start_gamma pos sm)

theorem timed_upper (out : u ∉ P.G) (g : v ∈ L.gset)
    (upper : X v ≠ some false) (lt : L.charge v + z - 1 < (m : ℝ)+1) :
    loss P u z (L.countB v) ≤ (m : ℝ) - 1 + P.rho u := by
  rw [charge,if_neg upper] at lt
  have le : (z : ℝ)+q < (m : ℝ)+1 := by linarith only [lt,L.premium]
  have le' : z + q < m+1 := by exact_mod_cast le
  have bound : (z : ℝ)+q ≤ m := by exact_mod_cast (show z+q ≤ m from by omega)
  have nu : X v ≠ none := by simpa using (Finset.mem_sdiff.mp g).2
  have e : X v = some true := by
    cases hv : X v with
    | none => contradiction
    | some b => cases b; contradiction; rfl
  rw [lossF out z (L.g_count g).1]
  simp [countB,Dense.flag,e]
  linarith only [bound,mul_nonneg (sub_nonneg.mpr L.toEvent.book.one)
    (sub_nonneg.mpr (L.outer out))]

theorem timed_lower (out : u ∉ P.G) (g : v ∈ L.gset)
    (lower : X v = some false) (le : (z : ℝ)+q+L.height ≤ (m : ℝ)+r) :
    loss P u z (L.countB v) ≤ (m : ℝ)+L.omega + L.net u := by
  rw [lossF out z (L.g_count g).1]
  simp [countB,Dense.flag,lower]
  linarith only [le,L.F out,L.p_eq,
    mul_nonneg (sub_nonneg.mpr L.atLeast) (sub_nonneg.mpr (L.outer out))]

theorem late (pos : 0 < L.omega) (out : u ∉ P.G) (g : v ∈ L.gset)
    (lt : L.charge v + z - 1 < (m : ℝ)+1) :
    loss P u z (L.countB v) ≤ (m : ℝ)+L.omega + L.net u := by
  by_cases l : X v = some false
  · rw [charge,if_pos l] at lt
    apply L.timed_lower out g l
    have e : (z : ℝ)+q+L.height < (m : ℝ)+r+1 := by
      linarith only [lt,L.save,L.p_eq,pos]
    have en : z + q + L.height < m+r+1 := by exact_mod_cast e
    exact_mod_cast (show z+q+L.height ≤ m+r from by omega)
  exact (L.timed_upper out g l lt).trans
    (by linarith only [L.outer out,L.net_nn u,pos])

theorem early (pos : 0 < L.omega) (out : u ∉ P.G) (g : v ∈ L.gset)
    (lt : L.charge v + z - 1 < (m : ℝ)+L.omega) :
    loss P u z (L.countB v) ≤ (m : ℝ) + L.net u ∧
    loss P u z (L.countB v) ≤ (m : ℝ) - 1 + L.omega + P.rho u + L.net u := by
  by_cases l : X v = some false
  · rw [charge,if_pos l] at lt
    have e : (z : ℝ)+q+L.height < (m : ℝ)+r := by linarith only [lt,L.save,L.p_eq]
    have en : z + q + L.height < m+r := by exact_mod_cast e
    have bound : (z : ℝ)+q+L.height+1 ≤ (m : ℝ)+r := by exact_mod_cast en
    rw [lossF out z (L.g_count g).1]
    simp [countB,Dense.flag,l]
    have mul := mul_nonneg (sub_nonneg.mpr L.atLeast) (sub_nonneg.mpr (L.outer out))
    constructor <;> linarith only [mul,bound,L.F out,L.p_eq,L.phase_lt,P.rho_pos u]
  have e := L.timed_upper out g l (m := m) (z := z) (by linarith only [lt,L.phase_lt])
  constructor <;> linarith only [e,L.outer out,L.net_nn u,pos]


end Ladder
end EFX.Board
