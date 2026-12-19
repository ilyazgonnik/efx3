import EFX.NarrowData

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

def First (P : Board ι) (q : ℕ) (t h : ℝ) (n R : ℕ) :=
  reaches P q t h (target h n) R
def Second (L : P.Ladder q t h X i j r a p d) (n R : ℕ) :=
  h - (⌊h⌋₊ : ℝ) < L.omega ∧
  ∃ z b m, L.height < z ∧ Selected P q t h X a L.height b z ∧
    n = L.height+1+m ∧ 0 < m ∧ m < L.fset.card ∧ z + m < R
def Weak (P : Board ι) (q : ℕ) (t h : ℝ) (n R : ℕ) :=
  reaches P q t h ((n : ℝ)-1) R ∧ ¬ First P q t h n R

namespace Base
variable (D : Base L n R)
include D

theorem choice (no : ¬ Solvable P.v P.s) :
    First P q t h n R ∨ Second L n R ∨ Weak P q t h n R := by
  have c := D.stockA
  rw [← D.ceiling] at c
  have eq : P.s 0 + (n + L.extras h) = L.fset.card*⌈h⌉₊ + L.extras h := by omega
  have rr := D.equation
  by_cases hit : First P q t h n R
  · exact Or.inl hit
  right
  by_cases lo : L.finalA < P.s 0
  · exfalso
    apply hit
    obtain ⟨w,f,k⟩ := L.first_target _ lo eq
    refine ⟨w,f,?_⟩
    unfold target at k ⊢
    rw [Nat.cast_add] at k
    have rz : (R : ℝ)+(L.extras h : ℝ) = r := by exact_mod_cast rr
    linarith only [k,mul_le_of_le_one_right (Nat.cast_nonneg (L.extras h)) (rhoF f),
      congrArg (fun y => y * P.rho w) rz]
  obtain ⟨late,frac,M,more,fewer,total⟩ := L.second_range D.after (le_of_not_gt lo)
  obtain ⟨z,b,zr,depth,sel⟩ := late_bid L late
  have cheap : z + M + P.s 2 < r := by
    by_contra! bad
    exact no (BidFirst.second (l := 0) L late frac sel depth more fewer
      (by simpa using total) (by rw [zero_mul]; omega) (by rw [zero_mul]; omega))
  by_cases le : L.height+1 < n
  · exact Or.inl ⟨late,z,b,n-(L.height+1),depth,sel,by omega,by omega,by omega,by omega⟩
  refine Or.inr ⟨⟨b,sel.donor,?_⟩,hit⟩
  have k := sel.meets
  rw [netF _ _ _ _ _ sel.donor] at k
  rcases le_total z R with ge|ge
  · have m : (n : ℝ) ≤ L.height + (1 : ℝ) := by exact_mod_cast (Nat.le_of_not_gt le)
    linarith only [k,m,mul_le_mul_of_nonneg_right
      (show (z : ℝ) ≤ R by exact_mod_cast ge) (P.rho_pos b).le]
  have m : (n : ℝ)+z ≤ L.height + (1 : ℝ) + R := by
    exact_mod_cast (show n+z ≤ L.height+1+R by omega)
  linarith only [k,m,mul_le_of_le_one_right
    (sub_nonneg.mpr (show (R : ℝ) ≤ z by exact_mod_cast ge)) (rhoF sel.donor)]

end Base

end EFX.Board.Narrow
