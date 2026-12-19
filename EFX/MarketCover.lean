import EFX.ClosedCover
import EFX.Ranking
import Mathlib.Data.Fintype.Powerset

noncomputable section
namespace EFX.Board
open Interval
variable {ι : Type} [Fintype ι] (P : Board ι)

theorem slow_score (q : ℕ) (i : ι) : Slow (fun t => P.score q t i) :=
  (flat (P.baseScore q i)).minimum (linear (P.baseScore q i - P.R i))

theorem closed_allowed (q : ℕ) (i j : ι) (z : Jump.Pick) :
    Closed (fun t => P.allowed q t (P.score q t i) j z) := by
  cases z with
  | none => exact Interval.compare (P.slow_score q i) (P.slow_score q j)
  | some z =>
    cases z with
    | false =>
      exact (Interval.compare (P.slow_score q j) (P.slow_score q i)).conj
        (Interval.compare (flat (P.R j)) identity)
    | true =>
      exact (Interval.compare (P.slow_score q j) (P.slow_score q i)).conj
        ((Interval.compare identity (flat (P.R j))).conj (Interval.const (j ∈ P.G)))

theorem closed_ranked (q : ℕ) (X : ι → Jump.Pick) :
    Closed (fun t => P.ranked q t X) := by
  refine (Interval.const (Jump.C X = P.s 2)).conj
    ((Interval.const (P.preferF q X)).conj ?_)
  unfold quoted
  apply someOf
  intro i
  refine (Interval.const (X i = none)).conj
    ((Interval.compare (flat ↑P.d) (P.slow_score q i)).conj ?_)
  exact every (fun j t => P.allowed q t (P.score q t i) j (X j))
    (fun j => P.closed_allowed q i j (X j))

theorem closed_stop (q : ℕ) : Closed (P.stop q) := by
  unfold stop
  apply every
  intro Z
  apply given
  intro _
  apply someOf
  intro i
  exact (Interval.const (i ∈ Z)).conj (Interval.compare (P.slow_score q i) (flat ↑P.d))

variable [DecidableEq ι]

def under (q : ℕ) (t : ℝ) := ∃ X, P.ranked q t X ∧ Jump.B P.G q X < P.s 1
def over (q : ℕ) (t : ℝ) := ∃ X, P.ranked q t X ∧ P.s 1 < Jump.B P.G q X

theorem closed_under (q : ℕ) : Closed (P.under q) := by
  unfold under
  apply someOf
  intro X
  exact (P.closed_ranked q X).conj (Interval.const _)

theorem closed_over (q : ℕ) : Closed (P.over q) := by
  unfold over
  apply someOf
  intro X
  exact (P.closed_ranked q X).conj (Interval.const _)

/-- If q is below the final layer, the original winners remain eligible
at the price floor throughout the entire stage. -/
def reserve (Z : Finset ι) :=
  Z.card = P.s 2 ∧ ∀ i ∈ Z, (P.d : ℝ) * P.R i ≤ P.K i

omit [DecidableEq ι] in
theorem stage_floor {Z : Finset ι} (hz : P.reserve Z) {q : ℕ} (hq : q < P.d)
    {t : ℝ} (ht : 1 ≤ t) : P.enough q t := by
  refine ⟨Z,hz.1,?_⟩
  intro i hi
  have le : (q : ℝ)+1 ≤ P.d := by exact_mod_cast (show q + 1 ≤ P.d from hq)
  have a := mul_le_mul_of_nonneg_right le (sub_nonneg.mpr (P.one_R i))
  unfold score baseScore
  apply le_min <;> linarith only [hz.2 i hi,a,ht,P.one_R i]

theorem cover [Nonempty ι] (bad : ¬ Solvable P.v P.s) {Z : Finset ι} (hz : P.reserve Z)
    {q : ℕ} (hq : q ≤ P.d) {t : ℝ} (ht : 1 ≤ t) :
    (P.over q t ∨ (q = P.d ∧ P.stop q t)) ∨ P.under q t := by
  by_cases e : q = P.d ∧ P.stop q t
  · exact Or.inl (Or.inr e)
  have av : P.enough q t := by
    rcases hq.eq_or_lt with a | a
    · exact P.enough_of_no_stop (fun b => e ⟨a,b⟩)
    · exact P.stage_floor hz a ht
  obtain ⟨X,H⟩ := P.select ht av
  rcases lt_trichotomy (Jump.B P.G q X) (P.s 1) with h | h | h
  · exact Or.inr ⟨X,H,h⟩
  · obtain ⟨c,_,_,_,f,ok⟩ := H
    exact (bad (solves hq f ok c h)).elim
  · exact Or.inl (Or.inl ⟨X,H,h⟩)

theorem traverse [Nonempty ι] (bad : ¬ Solvable P.v P.s) {Z : Finset ι}
    (hz : P.reserve Z) {q : ℕ} (hq : q ≤ P.d) {M : ℝ} (hm : 1 ≤ M)
    (start : P.under q M) :
    P.under q 1 ∨ ∃ t, 1 ≤ t ∧ t ≤ M ∧ P.under q t ∧
      (P.over q t ∨ (q = P.d ∧ P.stop q t)) := by
  rcases P.cover bad hz hq (le_refl 1) with endpt|finish
  · obtain ⟨t,a,b,h,l⟩ :=
      meet hm ((P.closed_over q).disj ((Interval.const (q = P.d)).conj (P.closed_stop q)))
        (P.closed_under q) endpt start (fun _ ht _ => P.cover bad hz hq ht)
    exact Or.inr ⟨t,a,b,l,h⟩
  · exact Or.inl finish

end EFX.Board
