import EFX.Check
import Mathlib.Data.List.FinRange

/-!
Deciding solvability for a fixed integer instance.

The direct decision procedure ranges over the finite box of assignments.
The witness-producing search uses a smaller tree. It decrements the stock,
prunes a branch as soon as two finished rows violate EFX, and assigns the
entire residual stock to the last agent. Both methods are complete.
-/
namespace EFX.Finite

variable {ι : Type} [Fintype ι] {v : ι → Good → ℤ} {s : Bundle} {X : Allocation ι}

/-- The finite box misses no complete allocation, even when some stocks vanish. -/
theorem decision_iff :
    (∃ B : Box ι s, Check.Valid v s (unpack B)) ↔ Solvable (integralRows v) s := by
  constructor
  · rintro ⟨_,valid⟩
    exact Check.solvable valid
  · rintro ⟨Y,hc,hf⟩
    let B : Box ι s := fun i p => ⟨Y i p,Nat.lt_succ_of_le (complete_le hc i p)⟩
    exact ⟨B,Check.valid_iff.mpr ⟨hc,hf⟩⟩

variable [DecidableEq ι]

/-- Direct exhaustive test. The search below also returns the allocation. -/
def result (v : ι → Good → ℤ) (s : Bundle) : Bool :=
  decide (∃ B : Box ι s, Check.Valid v s (unpack B))

theorem result_iff : result v s = true ↔ Solvable (integralRows v) s := by
  rw [result,decide_eq_true_eq,decision_iff]

private def choices (left : Bundle) : List Bundle :=
  (List.range (left 0 + 1)).flatMap fun a =>
    (List.range (left 1 + 1)).flatMap fun b =>
      (List.range (left 2 + 1)).map fun c => Check.row a b c

private theorem covers_choice {x left : Bundle} (h : ∀ p, x p ≤ left p) : x ∈ choices left := by
  refine List.mem_flatMap.mpr ⟨x 0,List.mem_range.mpr (Nat.lt_succ_of_le (h 0)),?_⟩
  refine List.mem_flatMap.mpr ⟨x 1,List.mem_range.mpr (Nat.lt_succ_of_le (h 1)),?_⟩
  refine List.mem_map.mpr ⟨x 2,List.mem_range.mpr (Nat.lt_succ_of_le (h 2)),?_⟩
  funext p
  have all : ∀ q : Good, q = 0 ∨ q = 1 ∨ q = 2 := by decide
  rcases all p with rfl | rfl | rfl <;> rfl

private def nextOptions (left : Bundle) (tail : List ι) :=
  if tail.isEmpty then [left] else choices left

private def place (X : Allocation ι) (i : ι) (x : Bundle) : Allocation ι :=
  fun j => if j = i then x else X j

private def Compatible (v : ι → Good → ℤ) (Y : Allocation ι) (todo : List ι) : Prop :=
  ∀ i, i ∉ todo → ∀ j, j ∉ todo → ∀ p, 0 < Y j p →
    Check.utility (v i) (Y j) ≤ Check.utility (v i) (Y i) + v i p

private instance (v : ι → Good → ℤ) (Y : Allocation ι) (todo : List ι) :
    Decidable (Compatible v Y todo) := by
  unfold Compatible
  infer_instance

private def visit (v : ι → Good → ℤ) (s : Bundle) :
    List ι → Bundle → Allocation ι → Option (Allocation ι)
  | [], _, Y => if Check.Valid v s Y then some Y else none
  | i::tail, left, Y =>
    (nextOptions left tail).findSome? fun x =>
      let Z := place Y i x
      if Compatible v Z tail then visit v s tail (left - x) Z else none

/-- Deterministic depth-first search in the supplied agent order.
Soundness holds for every list. Completeness requires it to list each
agent exactly once. -/
def search (v : ι → Good → ℤ) (s : Bundle) (order : List ι) : Option (Allocation ι) :=
  visit v s order s (fun _ _ => 0)

private theorem visit_sound {order : List ι} {left : Bundle} {Y : Allocation ι}
    (hit : visit v s order left Y = some X) : Check.Valid v s X := by
  induction order generalizing left Y with
  | nil =>
    rw [visit] at hit
    split at hit
    · cases hit; assumption
    · contradiction
  | cons i tail ih =>
    rw [visit] at hit
    obtain ⟨_,_,_,_,step,_⟩ := List.findSome?_eq_some_iff.mp hit
    dsimp only at step
    split at step
    · exact ih step
    · contradiction

theorem search_sound {order : List ι} (hit : search v s order = some X) :
    Complete s X ∧ Fair (integralRows v) X :=
  Check.valid_iff.mp (visit_sound hit)

private theorem some_of_member {α β : Type} {l : List α} {f : α → Option β}
    {a : α} (mem : a ∈ l) (hit : ∃ z, f a = some z) : ∃ z, l.findSome? f = some z := by
  induction l with
  | nil => simp at mem
  | cons b l ih =>
    rw [List.findSome?_cons]
    cases eq : f b with
    | some z => exact ⟨z,rfl⟩
    | none =>
      rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨z,yes⟩ := hit
        rw [eq] at yes
        contradiction
      · exact ih mem

private theorem visit_complete {order : List ι} {left : Bundle} {Y : Allocation ι}
    (valid : Check.Valid v s X)
    (stock : ∀ p, (order.map fun j => X j p).sum = left p)
    (agree : ∀ i, i ∉ order → Y i = X i) :
    ∃ Z, visit v s order left Y = some Z := by
  induction order generalizing left Y with
  | nil =>
    have eq : Y = X := funext fun i => agree i (by simp)
    exact ⟨X,by rw [visit,eq,if_pos valid]⟩
  | cons i tail ih =>
    have remaining (p : Good) : X i p + (tail.map fun j => X j p).sum = left p := by
      simpa using stock p
    have feasible : X i ∈ nextOptions left tail := by
      cases tail with
      | nil =>
        have eq : X i = left := funext fun p => by simpa using remaining p
        simp [nextOptions,eq]
      | cons j rest =>
        apply covers_choice
        intro p
        have := remaining p; omega
    have enough (p : Good) : (tail.map fun j => X j p).sum = (left - X i) p := by
      change _ = left p - X i p
      have := remaining p; omega
    have next (j : ι) (h : j ∉ tail) : place Y i (X i) j = X j := by
      by_cases e : j = i
      · simp [place,e]
      · exact (if_neg e).trans (agree j (by simp [e,h]))
    have good : Compatible v (place Y i (X i)) tail := by
      intro j hj k hk p hp
      rw [next k hk] at hp
      rw [next k hk,next j hj]
      exact valid.2 j k p hp
    rw [visit]
    apply some_of_member feasible
    dsimp only
    rw [if_pos good]
    exact ih enough next

theorem search_complete {order : List ι} (nd : order.Nodup) (cover : ∀ i, i ∈ order)
    (solution : Solvable (integralRows v) s) : ∃ X, search v s order = some X := by
  obtain ⟨Y,hc,hf⟩ := solution
  have all : order.toFinset = Finset.univ := by ext i; simp [cover]
  have stock (p : Good) : (order.map fun j => Y j p).sum = s p := by
    rw [← List.sum_toFinset _ nd,all]
    exact congrFun hc p
  exact visit_complete (Check.valid_iff.mpr ⟨hc,hf⟩) stock
    (fun i absent => (absent (cover i)).elim)

theorem search_iff {order : List ι} (nd : order.Nodup) (cover : ∀ i, i ∈ order) :
    (∃ X, search v s order = some X) ↔ Solvable (integralRows v) s :=
  ⟨fun ⟨X,h⟩ => ⟨X,search_sound h⟩,search_complete nd cover⟩

theorem failure_iff {order : List ι} (nd : order.Nodup) (cover : ∀ i, i ∈ order) :
    search v s order = none ↔ ¬Solvable (integralRows v) s := by
  rw [← search_iff nd cover,← Option.ne_none_iff_exists',not_not]

/-- Natural-numbered agents need no input order. -/
def solve {n : ℕ} (v : Fin n → Good → ℤ) (s : Bundle) : Option (Allocation (Fin n)) :=
  search v s (List.finRange n)

theorem solve_iff {n : ℕ} {v : Fin n → Good → ℤ} :
    (∃ X, solve v s = some X) ↔ Solvable (integralRows v) s :=
  search_iff (List.nodup_finRange n) List.mem_finRange

theorem solve_sound {n : ℕ} {v : Fin n → Good → ℤ} {X : Allocation (Fin n)}
    (h : solve v s = some X) : Complete s X ∧ Fair (integralRows v) X :=
  search_sound h

/-- A printable list of (A, B, C) counts in increasing agent order. -/
def table {n : ℕ} (X : Allocation (Fin n)) : List (ℕ × ℕ × ℕ) :=
  List.ofFn fun i => (X i 0, X i 1, X i 2)

/-- Evaluate with the Reading Guide data using
    #eval EFX.Finite.solveTable EFX.Check.guideValues EFX.Check.guideStock -/
def solveTable {n : ℕ} (v : Fin n → Good → ℤ) (s : Bundle) :
    Option (List (ℕ × ℕ × ℕ)) :=
  (solve v s).map table

theorem solveTable_sound {n : ℕ} {v : Fin n → Good → ℤ} {rows : List (ℕ × ℕ × ℕ)}
    (hit : solveTable v s = some rows) :
    ∃ X : Allocation (Fin n), table X = rows ∧ Complete s X ∧ Fair (integralRows v) X := by
  unfold solveTable at hit
  cases e : solve v s with
  | none => simp [e] at hit
  | some X =>
    refine ⟨X,?_,solve_sound e⟩
    simpa [e] using hit

theorem solveTable_iff {n : ℕ} {v : Fin n → Good → ℤ} :
    (∃ rows, solveTable v s = some rows) ↔ Solvable (integralRows v) s := by
  constructor
  · rintro ⟨rows,hit⟩
    obtain ⟨X,_,ok⟩ := solveTable_sound hit
    exact ⟨X,ok⟩
  · intro valid
    obtain ⟨X,hit⟩ := solve_iff.mpr valid
    exact ⟨table X,by simp [solveTable,hit]⟩

/-! The finite search finds a second allocation for the same four rows.
The separate certificate below checks the witness directly. -/
def alternative (i : Fin 4) : Bundle :=
  if i = 0 then Check.row 0 1 1
  else if i = 1 then Check.row 6 0 0
  else if i = 2 then Check.row 6 1 0
  else Check.row 1 5 0

theorem alternative_valid : Check.Valid Check.guideValues Check.guideStock alternative := by
  decide

theorem alternative_different : alternative ≠ Check.guideAllocation := by
  intro eq
  have bad := congrFun (congrFun eq 0) 0
  have ne : alternative 0 0 ≠ Check.guideAllocation 0 0 := by decide
  exact ne bad

end EFX.Finite

