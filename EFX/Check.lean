import EFX.RolesReal

/-!
An exact checker for integer profiles. Validity uses full-bundle integer
utilities. For each type present in a target bundle it permits just the
value of one copy of that type as a discount. The equivalence below links
these comparisons to the shared real definition with physical deletions.
-/
namespace EFX.Check
variable {ι : Type}

/-- Integral utility for exactly three types, in coordinate order. -/
def utility (w : Good → ℤ) (x : Bundle) : ℤ :=
  (x 0 : ℤ) * w 0 + (x 1 : ℤ) * w 1 + (x 2 : ℤ) * w 2

theorem utility_eq (v : ι → Good → ℤ) (i : ι) (x : Bundle) :
    value (integralRows v i) x = (utility (v i) x : ℝ) := by
  have enum : (Finset.univ : Finset Good) = {0,1,2} := by decide
  unfold value
  rw [enum]
  simp [integralRows,utility,Good]
  ring

variable [Fintype ι] {v : ι → Good → ℤ} {s : Bundle} {X : Allocation ι}

def Valid (v : ι → Good → ℤ) (s : Bundle) (X : Allocation ι) : Prop :=
  (∀ p, supply X p = s p) ∧
  ∀ i j p, 0 < X j p → utility (v i) (X j) ≤ utility (v i) (X i) + v i p

instance (v : ι → Good → ℤ) (s : Bundle) (X : Allocation ι) : Decidable (Valid v s X) := by
  unfold Valid
  infer_instance

theorem valid_iff : Valid v s X ↔ Complete s X ∧ Fair (integralRows v) X := by
  rw [fair_iff]
  constructor
  · rintro ⟨stock,test⟩
    refine ⟨funext stock,?_⟩
    intro i j p hp
    rw [utility_eq,utility_eq]
    unfold integralRows
    exact_mod_cast test i j p hp
  · rintro ⟨stock,test⟩
    refine ⟨congrFun stock,?_⟩
    intro i j p hp
    have h := test i j p hp
    rw [utility_eq,utility_eq] at h
    unfold integralRows at h
    exact_mod_cast h

theorem solvable (h : Valid v s X) : Solvable (integralRows v) s :=
  ⟨X,valid_iff.mp h⟩

/-- Boolean interface for finite instances with executable enumeration. -/
def accepts (v : ι → Good → ℤ) (s : Bundle) (X : Allocation ι) : Bool :=
  decide (Valid v s X)

theorem accepts_iff :
    accepts v s X = true ↔ Complete s X ∧ Fair (integralRows v) X :=
  by rw [accepts,decide_eq_true_eq,valid_iff]

/-! ### Reading guide, the four-row instance -/

def row {α : Type} (a b c : α) (p : Good) := if p = 0 then a else if p = 1 then b else c

def guideValues (i : Fin 4) : Good → ℤ :=
  if i = 0 then row 10 9 54
  else if i = 1 then row 10 2 1
  else if i = 2 then row 10 14 1
  else row 10 30 148

def guideStock : Bundle := row 13 7 1

def guideAllocation (i : Fin 4) : Bundle :=
  if i = 0 then row 5 1 0
  else if i = 1 then row 6 0 0
  else if i = 2 then row 2 5 0
  else row 0 1 1

/-- The kernel checks every stock and every ordered pair and deletion. -/
theorem guide_valid : Valid guideValues guideStock guideAllocation := by decide

theorem guide_solvable : Solvable (integralRows guideValues) guideStock :=
  solvable guide_valid

def guideOwn (i : Fin 4) : ℤ :=
  if i = 0 then 59 else if i = 1 then 60 else if i = 2 then 90 else 178

def guideMaximum (i : Fin 4) : ℤ :=
  if i = 0 then 56 else if i = 1 then 50 else if i = 2 then 54 else 160

/-- The two numerical columns of the guide. The claimed largest remainder
is checked both as an upper bound and as an attained value. -/
theorem guide_table : ∀ i : Fin 4,
    utility (guideValues i) (guideAllocation i) = guideOwn i ∧
    (∀ j p, i ≠ j → 0 < guideAllocation j p →
      utility (guideValues i) (guideAllocation j) - guideValues i p ≤ guideMaximum i) ∧
    (∃ j p, i ≠ j ∧ 0 < guideAllocation j p ∧
      utility (guideValues i) (guideAllocation j) - guideValues i p = guideMaximum i) := by
  decide

/-! ### The skipped integer

All values and prices in this calculation are expressed in the original
integer units. Thus T = 10 τ, and the critical premium is T = 16.
The C score is the raised C value minus the best ordinary surplus at
depth 4. There is exactly one C winner.
-/
def rating (i : Fin 4) := max (guideValues i 0) (guideValues i 1)
def raised (i : Fin 4) := max (guideValues i 0) (guideValues i 2)

noncomputable def guideScore (T : ℝ) (i : Fin 4) : ℝ :=
  (raised i : ℝ) - 4 * ((rating i : ℝ) - (guideValues i 0 : ℝ)) -
    max 0 ((rating i : ℝ) - T)

def guideWinner (T : ℝ) (i : Fin 4) : Prop := ∀ j, guideScore T j ≤ guideScore T i

noncomputable def ordinaryB (T : ℝ) (winner i : Fin 4) : ℕ :=
  if i = winner then 0
  else if guideValues i 1 ≤ guideValues i 0 then 0
  else if T < (rating i : ℝ) then 5 else 4

noncomputable def guideDemand (T : ℝ) (winner : Fin 4) : ℕ :=
  ordinaryB T winner 0 + ordinaryB T winner 1 +
    ordinaryB T winner 2 + ordinaryB T winner 3

private theorem guide_scores {T : ℝ} (lo : 14 < T) (hi : T < 30) :
    guideScore T 0 = 54 ∧ guideScore T 1 = 10 ∧ guideScore T 2 = -6 ∧
    guideScore T 3 = T+38 := by
  have a : max 0 (10-T) = 0 := max_eq_left (by linarith)
  have b : max 0 (14-T) = 0 := max_eq_left (by linarith)
  have c : max 0 (30-T) = 30-T := max_eq_right (by linarith)
  norm_num [guideScore,show raised 0 = 54 by decide,show raised 1 = 10 by decide,
    show raised 2 = 10 by decide,show raised 3 = 148 by decide,
    show rating 0 = 10 by decide,show rating 1 = 10 by decide,
    show rating 2 = 14 by decide,show rating 3 = 30 by decide,
    show guideValues 0 0 = 10 by decide,show guideValues 1 0 = 10 by decide,
    show guideValues 2 0 = 10 by decide,show guideValues 3 0 = 10 by decide,a,b,c]
  ring

theorem guide_demands {T : ℝ} (lo : 14 < T) (hi : T < 30) :
    guideDemand T 0 = 9 ∧ guideDemand T 3 = 4 := by
  norm_num [guideDemand,ordinaryB,show rating 2 = 14 by decide,show rating 3 = 30 by decide,
    show guideValues 0 1 ≤ guideValues 0 0 by decide,
    show guideValues 1 1 ≤ guideValues 1 0 by decide,
    show ¬ guideValues 2 1 ≤ guideValues 2 0 by decide,
    show ¬ guideValues 3 1 ≤ guideValues 3 0 by decide,hi,not_lt.mpr lo.le]
  decide

/-- For all premiums in the open interval around the event, these are
precisely the possible winners and their corresponding B demands. -/
theorem guide_event {T : ℝ} (lo : 14 < T) (hi : T < 30) (i : Fin 4) :
    guideWinner T i ↔ (i = 0 ∧ T ≤ 16 ∧ guideDemand T i = 9) ∨
      (i = 3 ∧ 16 ≤ T ∧ guideDemand T i = 4) := by
  obtain ⟨a,b,c,d⟩ := guide_scores lo hi
  have all : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have count := guide_demands lo hi
  constructor
  · intro h
    have ha := h 0
    have hd := h 3
    rcases all i with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,by linarith,count.1⟩
    · exfalso; linarith
    · exfalso; linarith
    · exact Or.inr ⟨rfl,by linarith,count.2⟩
  · intro h j
    rcases h with ⟨rfl,hT,_⟩ | ⟨rfl,hT,_⟩ <;>
      rcases all j with rfl | rfl | rfl | rfl <;> linarith

/-- As the premium falls past 16, the demand switches from four copies
to nine. Both endpoints are supported at equality. -/
theorem guide_jump {T : ℝ} (lo : 14 < T) (hi : T < 30) :
    (16 ≤ T → guideWinner T 3 ∧ guideDemand T 3 = 4) ∧
    (T ≤ 16 → guideWinner T 0 ∧ guideDemand T 0 = 9) := by
  obtain ⟨big,small⟩ := guide_demands lo hi
  exact ⟨fun h => ⟨(guide_event lo hi 3).mpr (.inr ⟨rfl,h,small⟩),small⟩,
    fun h => ⟨(guide_event lo hi 0).mpr (.inl ⟨rfl,h,big⟩),big⟩⟩

theorem guide_skipped {T : ℝ} (lo : 14 < T) (hi : T < 30)
    {i : Fin 4} (winner : guideWinner T i) : guideDemand T i ≠ guideStock 1 := by
  have seven : guideStock 1 = 7 := by decide
  rcases (guide_event lo hi i).mp winner with ⟨_,_,e⟩ | ⟨_,_,e⟩ <;> omega

end EFX.Check

