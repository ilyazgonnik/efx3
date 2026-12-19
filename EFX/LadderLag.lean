import EFX.LadderWindow
import EFX.LadderFixed

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


variable {m : ℕ} {c : ℝ}
include L

theorem atStart (pos : 0 < L.omega) (le : L.startM ≤ m) :
    L.height+1 ≤ m ∧ L.height+1 ≤ L.fset.card*m := by
  have k := L.start_height pos le
  have h : m ≤ L.fset.card*m := Nat.le_mul_of_pos_left m L.cardpos
  omega

/-- Concentration also handles the early G increments of the *next*
layer. This gives a common argument for the initial and final endpoints. -/
theorem lag (pos : 0 < L.omega) (sm : L.startM ≤ m)
    (low : (m : ℝ)-1+L.omega ≤ c) (hi : c ≤ h) (phase : c ≤ m+L.omega)
    (l : L.base m - 1 + L.extras (m-1+L.omega) ≤ P.s 0)
    (u : P.s 0 ≤ L.base m - 1 + L.extras c) : Solvable P.v P.s := by
  let A : ι → ℕ := fun v => if v = d then m-(L.height+1) else m
  let n := P.s 0 - (L.base m - 1)
  have lo : L.extras (m-1+L.omega) ≤ n := by unfold n; omega
  have top : n ≤ L.extras c := by unfold n; omega
  obtain ⟨Z,zs,T⟩ := ticks L.gset L.charge d _ _ low n lo top
  have ad : (A d : ℝ) = (m : ℝ)-L.height-1 := by
    rw [show A d = m-(L.height+1) from if_pos rfl,Nat.cast_sub (L.atStart pos sm).1]
    push_cast; ring
  have ao (v : ι) (o : v ∈ L.others d) : A v = m := if_neg (L.other_ne o)
  have sumO : (∑ v ∈ L.others d, A v) = (L.fset.card-1)*m := by
    rw [← L.others_size d,← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl ao
  have ab : (∑ v ∈ L.pool d, A v) = L.base m - 1 := by
    rw [pool,Finset.sum_insert (fun o => L.other_ne o rfl),sumO,
      show A d = m-(L.height+1) from if_pos rfl,Nat.sub_mul,one_mul,base]
    have e := L.atStart pos sm
    have mpos : m ≤ L.fset.card*m := Nat.le_mul_of_pos_left m L.cardpos
    omega
  have bill (v : ι) (e : v ∈ L.pool d) : L.Bill A v - 1 ≤ (m : ℝ)-1+L.omega := by
    rcases Finset.mem_insert.mp e with f|f
    · subst v
      rw [Bill,quote,if_pos rfl,ad]
      linarith only [L.p_eq]
    rw [Bill,quote,if_neg (L.other_ne f),ao v f]
    linarith
  have x (v : ι) (g : v ∈ L.gset) (gpos : 0 < Z v) :
      L.charge v + Z v - 1 < (m : ℝ) + L.omega :=
    (T.cap v g gpos).trans_le phase
  apply L.single (A := A) (Z := Z)
  refine ⟨?_,fun v g k => (T.cap v g k).trans_le hi,T.paid,
    fun v f => (bill v f).trans (low.trans hi),
    fun v f w g => (bill v f).trans (T.low w g),?_,?_,?_,?_,?_,?_⟩
  · rw [ab,zs]
    unfold n
    exact Nat.add_sub_of_le (by omega)
  · intro v f u g
    rw [ao u g]
    exact (bill v f).trans (by linarith only [L.phase_lt])
  · intro v f
    rw [ad,ao v f]
    linarith only [L.bounds.1,mul_le_mul_of_nonneg_left L.gamma_rho (Nat.cast_nonneg r (α := ℝ))]
  · intro v g k u o
    have e := (L.early pos (L.other_out o) g (x v g k)).1
    rwa [L.fzero (L.other_f o),add_zero,← ao u o] at e
  · intro v g k
    rw [ad]
    have e := (L.early pos L.donor g (x v g k)).2
    linarith only [e,L.donor_eq,L.p_eq]
  · intro u o
    rw [ao u o]
    exact L.start_bare pos sm (L.other_f o)
  rw [ad]
  have e := Nat.cast_le (α := ℝ) |>.mpr (L.start_height pos sm)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub L.bound,Nat.cast_one] at e
  linarith


end Ladder
end EFX.Board
