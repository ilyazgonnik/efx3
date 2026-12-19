import EFX.Integer
import EFX.Generic

namespace EFX

/-- The remaining task is stated as a proposition, not assumed as an axiom.
All hypotheses except the requested existence conclusion are properties of the input. -/
def Frontier (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (z : ι → Good → ℤ) (s : Bundle) (a b c : Good) (G Z : Finset ι) (d : ℕ) (h : ℝ),
    Residual (integralRows z) s a b c G Z d h →
    Mixed (integralRows z) a b →
    Distinguishes (integralRows z) s →
    Solvable (integralRows z) s

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Reduction to strict integer profiles after all verified branches. -/
theorem frontier_suffices (gap : Frontier ι) : ThreeTypesWithZeros ι := by
  apply integer_suffices
  intro z s hz
  let D := size s + 1
  have hd (p : Good) : s p < D := by
    apply Nat.lt_succ_of_le
    exact Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  apply Digits.pullback z s hd
  apply fixed_rows (Digits.sharp_positive (Nat.succ_pos _) hz)
  intro s' a b c G Z d h hsub H hm
  exact gap _ _ _ _ _ _ _ _ _ H hm
    (Digits.distinguishes z s' (fun p => (hsub p).trans_lt (hd p)))

theorem frontier_iff : ThreeTypesWithZeros ι ↔ Frontier ι := by
  constructor
  · exact fun h z s _ _ _ _ _ _ _ H _ _ => h _ s (positive_nonnegative H.pos)
  · exact frontier_suffices

/-- The original statement with two surplus types and one scarce type. -/
def Requested (ι : Type) [Fintype ι] : Prop :=
  ∀ (v : Values ι) (s : Bundle) (t : ι → Good),
    Positive v → Favorite v t → fans t 0 < s 0 → fans t 1 < s 1 →
      0 < s 2 → s 2 < fans t 2 → Solvable v s

theorem requested_of_frontier (gap : Frontier ι) : Requested ι := by
  intro v s t hv _ _ _ _ _
  exact frontier_suffices gap v s (positive_nonnegative hv)

end EFX
