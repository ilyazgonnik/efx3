import EFX.LadderEarly

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


include L
variable {m : ℕ}

theorem start_floor : L.startM ≤ ⌊h⌋₊ := by
  apply Nat.le_floor
  exact L.begin_le.trans L.qh

theorem first_stock : L.base L.startM - 1 ≤ L.start := by
  have e : (L.startM : ℝ) <
      (⌈(q : ℝ)-a-p⌉₊ : ℝ) + L.height + 2 := by
    linarith only [Nat.le_ceil ((q : ℝ)-a-p),L.begin_le,L.p_eq,L.phase_lt]
  have le : L.startM < ⌈(q : ℝ)-a-p⌉₊ + L.height + 2 := by exact_mod_cast e
  have sq : L.startM ≤ q := by
    have h : (L.startM : ℝ) ≤ q := by linarith only [L.begin_le,L.disc]
    exact_mod_cast h
  have mul := Nat.mul_le_mul_left (L.fset.card-1) sq
  rw [Nat.sub_mul,one_mul] at mul
  unfold base start
  omega

/-- Every earlier full layer or the preceding endpoint. -/
theorem through (pos : 0 < L.omega) (many : 2 ≤ L.fset.card)
    (start : L.start ≤ P.s 0) (sm : L.startM ≤ m) (mh : (m : ℝ) ≤ h)
    (limit : P.s 0 < L.stage m) : Solvable P.v P.s := by
  induction m, sm using Nat.le_induction with
  | base =>
    have high := L.phase_lt
    apply L.lag pos le_rfl _ mh _ _ _
    · linarith
    · linarith
    · rw [L.extras_zero (by linarith only [L.begin_le,high]),Nat.add_zero]
      exact L.first_stock.trans start
    · unfold stage at limit; omega
  | succ m sm ih =>
    by_cases l : P.s 0 < L.stage m
    · apply ih _ l
      push_cast at mh
      linarith
    apply L.fill pos many sm _ mh _ (le_of_not_gt l) _
    · push_cast; linarith only [L.phase_lt]
    · push_cast; exact le_rfl
    · unfold stage at limit; omega

theorem final_bound (pos : 0 < L.omega) :
    L.finalA ≤ L.base (⌊h⌋₊+1)-1 + L.extras h := by
  have z : ⌈h⌉₊ ≤ ⌊h⌋₊+1 := by
    rw [Nat.ceil_le,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one h).le
  have ht := L.atStart pos L.start_floor
  have y : ⌈h-p⌉₊ ≤ ⌊h⌋₊-L.height := by
    rw [Nat.ceil_le,Nat.cast_sub (le_trans (Nat.le_succ _) ht.1)]
    linarith only [Nat.lt_floor_add_one h,L.p_eq,pos]
  have mul := Nat.mul_le_mul_left (L.fset.card-1) z
  rw [Nat.sub_mul _ 1 (⌊h⌋₊+1),one_mul] at mul
  have cover := Nat.le_mul_of_pos_left (⌊h⌋₊ + 1) L.cardpos
  unfold finalA base
  omega

theorem moving (pos : 0 < L.omega) (many : 2 ≤ L.fset.card)
    (start : L.start ≤ P.s 0) (last : P.s 0 ≤ L.endA) : Solvable P.v P.s := by
  have mh : (⌊h⌋₊ : ℝ) ≤ h :=
    Nat.floor_le (le_trans (Nat.cast_nonneg _) L.hq)
  by_cases low : P.s 0 < L.stage ⌊h⌋₊
  · exact L.through pos many start L.start_floor mh low
  by_cases w : h-(⌊h⌋₊ : ℝ) < L.omega
  · rw [endA,if_pos ⟨many,w⟩,lastA] at last
    have e : (⌊h⌋₊ : ℝ)-1 + L.omega ≤ ⌊h⌋₊ := by linarith only [L.phase_lt]
    apply L.lag pos L.start_floor (e.trans mh) le_rfl _ _ _
    · linarith
    · unfold stage at low
      have := L.extras_mono e
      omega
    · unfold base
      omega
  rw [endA,if_neg (fun e => w e.2)] at last
  exact L.fill pos many L.start_floor (by linarith only [not_lt.mp w]) le_rfl
    (Nat.lt_floor_add_one h).le (le_of_not_gt low) (last.trans (L.final_bound pos))

/-- All integer stocks in the F ladder interval. No genericity of prices
or of the individual valuations is required. -/
theorem solve (start : L.start ≤ P.s 0) (last : P.s 0 ≤ L.endA) : Solvable P.v P.s := by
  by_cases reg : L.omega ≤ 0 ∨ L.fset.card = 1
  · apply L.fixed reg start
    have no : ¬(2 ≤ L.fset.card ∧ h-(⌊h⌋₊ : ℝ) < L.omega) := by
      rintro ⟨n,w⟩
      have mh : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le (le_trans (Nat.cast_nonneg _) L.hq)
      rcases reg with z|z
      · linarith only [mh,w,z]
      · omega
    rwa [endA,if_neg no] at last
  push_neg at reg
  exact L.moving reg.1 (by have := L.cardpos; omega) start last

end Ladder
end EFX.Board
