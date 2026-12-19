import EFX.Roles
import EFX.Limits
import Mathlib.Data.Real.Archimedean

/-!
Bridge from the integral, common-order construction to the shared real EFX
definitions. Coordinates 0, 1, 2 are A, B, C respectively.
-/
namespace EFX
variable {ι : Type}

def materialize (X : ι → Roles.Bundle) (x : ι → ℕ) : Allocation ι :=
  fun i p => if p = 0 then x i else if p = 1 then (X i).1 else if (X i).2 then 1 else 0

noncomputable def integralRows (v : ι → Good → ℤ) : Values ι := fun i p => (v i p : ℝ)

private theorem materialize_value (X : ι → Roles.Bundle) (x : ι → ℕ)
    (v : ι → Good → ℤ) (i j : ι) :
    value (integralRows v i) (materialize X x j) =
      (Roles.worth (fun l => v l 0) (fun l => v l 1) (fun l => v l 2) X x i j : ℝ) := by
  have enum : (Finset.univ : Finset Good) = {0,1,2} := by decide
  unfold value
  rw [enum]
  cases e : (X j).2 <;> simp [materialize,Roles.worth,integralRows,e,Good]
  ring

private theorem materialize_fair (X : ι → Roles.Bundle) (x : ι → ℕ)
    (v : ι → Good → ℤ)
    (h : Roles.Exact (fun l => v l 0) (fun l => v l 1) (fun l => v l 2) X x) :
    Fair (integralRows v) (materialize X x) := by
  apply (fair_iff _ _).mpr
  intro i j p hp
  rw [materialize_value,materialize_value]
  obtain ⟨ha,hb,hc⟩ := h i j
  have enum : ∀ p : Good, p = 0 ∨ p = 1 ∨ p = 2 := by decide
  unfold integralRows
  rcases enum p with rfl | rfl | rfl
  · have hpos : 0 < x j := by simpa [materialize] using hp
    exact_mod_cast ha hpos
  · have hpos : 0 < (X j).1 := by simpa [materialize,Good] using hp
    exact_mod_cast hb hpos
  · have flag : (X j).2 = true := by
      cases e : (X j).2 <;> simp [materialize,Good,e] at hp ⊢
    exact_mod_cast hc flag

variable [Fintype ι] {s : Bundle}

private theorem rows_sum (f : ι → ℕ) :
    ((Finset.univ : Finset ι).toList.map f).sum = ∑ i, f i := by
  classical
  rw [← List.sum_toFinset f (Finset.nodup_toList _),Finset.toList_toFinset]

/-- The standalone integer construction returns an actual complete EFX
allocation for the shared three-type definition. -/
theorem common_order_integral (v : ι → Good → ℤ) (hv : ∀ i, 0 ≤ v i 0)
    (hk : 0 < s 2) (hm : s 2 < Fintype.card ι)
    (hr : ∀ i, v i 0 ≤ v i 1)
    (strong : s 2 ≤ (Finset.univ.filter fun i => v i 1 ≤ v i 2).card) :
    Solvable (integralRows v) s := by
  classical
  let xs := (Finset.univ : Finset ι).toList
  let m := Fintype.card ι - s 2
  have pos : 0 < m := by unfold m; omega
  have cover (i : ι) : i ∈ xs := by simp [xs]
  have len : xs.length = m+s 2 := by simp [xs,m]; omega
  have count : s 2 ≤ Roles.strongCount xs (fun i => v i 1) (fun i => v i 2) := by
    rw [Roles.strong_sum,rows_sum]
    rwa [Finset.card_filter] at strong
  obtain ⟨X,x,ha,hb,hc,fair⟩ := Roles.common_order_int (Finset.nodup_toList _)
    cover pos hk len hv hr count (s 0) (s 1)
  rw [rows_sum] at ha hb hc
  refine ⟨materialize X x,?_,materialize_fair X x v fair⟩
  unfold Complete
  funext p
  have enum : ∀ p : Good, p = 0 ∨ p = 1 ∨ p = 2 := by decide
  rcases enum p with rfl | rfl | rfl
  · simpa [supply,materialize] using ha
  · simpa [supply,materialize,Good] using hb
  · simpa [supply,materialize,Good] using hc


/-- Approximation by integral valuations, preserving every weak ordering
of types. The definition does not require a common ordering. -/
noncomputable def floorRows (N : ℕ) (v : Values ι) (i : ι) (p : Good) : ℤ :=
  ⌊(N : ℝ) * v i p⌋

omit [Fintype ι] in
theorem floor_mono_rows (v : Values ι) (N : ℕ) (i : ι) {p q : Good}
    (h : v i p ≤ v i q) : floorRows N v i p ≤ floorRows N v i q :=
  Int.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

omit [Fintype ι] in
theorem floor_nonnegative {v : Values ι} (hv : Nonnegative v) (N : ℕ) (i : ι) (p : Good) :
    0 ≤ floorRows N v i p :=
  Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hv i p))

omit [Fintype ι] in
theorem floor_estimate (v : Values ι) (N : ℕ) (i : ι) (x : Bundle) :
    value (integralRows (floorRows N v) i) x ≤ (N : ℝ) * value (v i) x ∧
    (N : ℝ) * value (v i) x ≤ value (integralRows (floorRows N v) i) x + (size x : ℝ) := by
  unfold value size
  rw [Finset.mul_sum,Nat.cast_sum,← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro p _
    calc
      _ ≤ (x p : ℝ) * ((N : ℝ)*v i p) :=
        mul_le_mul_of_nonneg_left (Int.floor_le _) (Nat.cast_nonneg _)
      _ = _ := by ring
  · apply Finset.sum_le_sum
    intro p _
    calc
      _ = (x p : ℝ) * ((N : ℝ)*v i p) := by ring
      _ ≤ (x p : ℝ) * ((⌊(N : ℝ)*v i p⌋ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Int.lt_floor_add_one _).le (Nat.cast_nonneg _)
      _ = _ := by rw [mul_add,mul_one]; rfl

omit [Fintype ι] in
theorem floor_violation {v : Values ι} {X : Allocation ι} (hf : ¬ Fair v X) :
    ∃ L : ℕ, ∀ N : ℕ, L < N → ¬ Fair (integralRows (floorRows N v)) X := by
  unfold Fair at hf
  push_neg at hf
  obtain ⟨i,j,p,hp,hlt⟩ := hf
  let y := erase (X j) p
  let gap := value (v i) y - value (v i) (X i)
  have hg : 0 < gap := sub_pos.mpr hlt
  obtain ⟨L,large⟩ := exists_nat_gt ((size y : ℝ) / gap)
  refine ⟨L,?_⟩
  intro N hN fair
  have more : (L : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have cmp := (div_lt_iff₀ hg).mp (large.trans more)
  have lower := (floor_estimate v N i y).2
  have upper := (floor_estimate v N i (X i)).1
  have step : value (integralRows (floorRows N v) i) y ≤
      value (integralRows (floorRows N v) i) (X i) := fair i j p hp
  unfold gap at cmp
  linarith only [cmp,lower,upper,step]

/-- Cofinal integral approximants suffice for any real three-type profile.
Each infeasible EFX comparison has a finite threshold, and the complete
allocations fit into a finite box. -/
theorem floor_cofinal (v : Values ι) (s : Bundle)
    (h : ∀ L : ℕ, ∃ N : ℕ, L < N ∧ Solvable (integralRows (floorRows N v)) s) :
    Solvable v s := by
  classical
  by_contra hn
  have each (B : Box ι s) :
      ∃ L : ℕ, ∀ N : ℕ, L < N → Complete s (unpack B) →
        ¬Fair (integralRows (floorRows N v)) (unpack B) := by
    by_cases hc : Complete s (unpack B)
    · obtain ⟨L,bad⟩ := floor_violation (v := v) (X := unpack B) (fun f => hn ⟨unpack B,hc,f⟩)
      exact ⟨L,fun N hN _ => bad N hN⟩
    · exact ⟨0,fun _ _ hc' => (hc hc').elim⟩
  let threshold := fun B => (each B).choose
  have ne : (Finset.univ : Finset (Box ι s)).Nonempty :=
    ⟨fun _ _ => ⟨0,Nat.succ_pos _⟩,Finset.mem_univ _⟩
  obtain ⟨B,_,hmax⟩ := Finset.exists_max_image Finset.univ threshold ne
  obtain ⟨N,hN,X,hc,hf⟩ := h (threshold B)
  let A : Box ι s := fun i p => ⟨X i p,Nat.lt_succ_of_le (complete_le hc i p)⟩
  exact (each A).choose_spec N (lt_of_le_of_lt (hmax A (Finset.mem_univ _)) hN) hc hf

theorem floor_solution (v : Values ι) (s : Bundle)
    (h : ∀ N : ℕ, 0 < N → Solvable (integralRows (floorRows N v)) s) :
    Solvable v s :=
  floor_cofinal v s (fun L => ⟨L+1,Nat.lt_succ_self L,h _ (Nat.succ_pos L)⟩)

/-- Complete real EFX for a common B-over-A order with at least as many
C-strong agents as C copies. There are no restrictions on the stocks
of A and B, no strict comparisons and no genericity hypothesis. -/
theorem common_order_real {v : Values ι} (hv : Nonnegative v)
    (hk : 0 < s 2) (hm : s 2 < Fintype.card ι) (hr : ∀ i, v i 0 ≤ v i 1)
    (strong : s 2 ≤ (Finset.univ.filter fun i => v i 1 ≤ v i 2).card) :
    Solvable v s := by
  apply floor_solution
  intro N _
  apply common_order_integral (floorRows N v) (fun i => floor_nonnegative hv N i 0) hk hm
    (fun i => floor_mono_rows v N i (hr i))
  apply le_trans strong
  apply Finset.card_le_card
  intro i hi
  obtain ⟨mem,le⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨mem,floor_mono_rows v N i le⟩

end EFX

