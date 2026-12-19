import EFX.Reduction
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Push

namespace EFX
variable {ι : Type} [Fintype ι]

noncomputable def perturbed (v : Values ι) (e : ℝ) : Values ι :=
  fun i p => v i p + e

omit [Fintype ι] in
theorem value_perturbed (v : Values ι) (e : ℝ) (i : ι) (x : Bundle) :
    value (perturbed v e i) x = value (v i) x + (size x : ℝ) * e := by
  simp [value,perturbed,mul_add,Finset.sum_add_distrib,size,Finset.sum_mul]

omit [Fintype ι] in
/-- A single strict violation persists for all sufficiently small positive perturbations. -/
theorem violation_persists {v : Values ι} {X : Allocation ι} (hf : ¬ Fair v X) :
    ∃ d : ℝ, 0 < d ∧ ∀ e : ℝ, 0 < e → e ≤ d → ¬Fair (perturbed v e) X := by
  unfold Fair at hf
  push_neg at hf
  obtain ⟨i,j,p,hp,hlt⟩ := hf
  let gap := value (v i) (erase (X j) p) - value (v i) (X i)
  have hg : 0 < gap := sub_pos.mpr hlt
  have hd : 0 < (size (X i) : ℝ) + 1 := by positivity
  refine ⟨gap / ((size (X i) : ℝ) + 1), div_pos hg hd, ?_⟩
  intro e he he' h
  have hh := h i j p hp
  rw [value_perturbed,value_perturbed] at hh
  have hsmall := (le_div_iff₀ hd).mp he'
  have hnn : 0 ≤ (size (erase (X j) p) : ℝ) * e := by positivity
  unfold gap at hsmall
  linarith only [hsmall,he,hh,hnn]

abbrev Box (ι : Type) (s : Bundle) := ι → (p : Good) → Fin (s p + 1)

def unpack {s : Bundle} (B : Box ι s) : Allocation ι := fun i p => (B i p).val

/-- The minimum of finitely many positive tolerances supplies a single perturbation. -/
theorem closed_solution (v : Values ι) (s : Bundle)
    (h : ∀ d : ℝ, 0 < d → Solvable (perturbed v d) s) : Solvable v s := by
  classical
  by_contra hn
  have each (B : Box ι s) :
      ∃ d : ℝ, 0 < d ∧ ∀ e : ℝ, 0 < e → e ≤ d →
        Complete s (unpack B) → ¬Fair (perturbed v e) (unpack B) := by
    by_cases hc : Complete s (unpack B)
    · obtain ⟨d,hd,hf⟩ := violation_persists (v := v) (X := unpack B)
        (fun f => hn ⟨unpack B,hc,f⟩)
      exact ⟨d,hd,fun e hp he _ => hf e hp he⟩
    · exact ⟨1,one_pos,fun _ _ _ hc' => (hc hc').elim⟩
  let tol := fun B => (each B).choose
  have ne : (Finset.univ : Finset (Box ι s)).Nonempty :=
    ⟨fun _ _ => ⟨0,Nat.succ_pos _⟩,Finset.mem_univ _⟩
  obtain ⟨B,_,hmin⟩ := Finset.exists_min_image Finset.univ tol ne
  have hp : 0 < tol B := (each B).choose_spec.1
  obtain ⟨X,hc,hf⟩ := h (tol B) hp
  let A : Box ι s := fun i p => ⟨X i p,Nat.lt_succ_of_le (complete_le hc i p)⟩
  exact (each A).choose_spec.2 (tol B) hp (hmin A (Finset.mem_univ _)) hc hf

theorem allow_zero (h : ThreeTypes ι) : ThreeTypesWithZeros ι := by
  intro v s hv
  apply closed_solution
  intro e he
  exact h _ _ (fun i p => add_pos_of_nonneg_of_pos (hv i p) he)

theorem general_iff_scarce [Nonempty ι] :
    ThreeTypesWithZeros ι ↔ ScarceCase ι :=
  ⟨fun h v s hv _ _ => h v s (positive_nonnegative hv),
   fun h => allow_zero (from_scarce h)⟩

end EFX
