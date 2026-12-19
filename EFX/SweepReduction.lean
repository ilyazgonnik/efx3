import EFX.Canonical
import EFX.EndCases

/-!
The sweep is instantiated at the normalized input of the main theorem.
All three remaining families have explicit numerical entry conditions.
-/
noncomputable section
namespace EFX
open Board
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Board

structure Input (P : Board ι) (Z : Finset ι) (p : ℝ) : Prop where
  rows : ∃ (U : ℤ) (r k : ι → ℤ), 0 < U ∧ P.v = integralRows (Crossing.Return.rows U r k)
  rem : Residual P.v P.s 0 1 2 P.G Z P.d p
  orders : Mixed P.v 0 1
  strict : Distinguishes P.v P.s
  largeA : (P.d+1) * (P.Gᶜ \ Z).card < P.s 0

variable {P : Board ι} {Z : Finset ι} {p : ℝ}

theorem Input.sectionAt (H : P.Input Z p) : P.SectionAt Z p := by
  refine ⟨H.rem.count,H.rem.lower,H.rem.upper,?_,?_⟩
  · intro i hi
    apply le_of_mul_le_mul_right _ (P.pos i 0)
    rw [mul_assoc,P.Rc,P.Kc]
    exact H.rem.winner i hi
  · intro i hi
    apply le_of_mul_le_mul_right _ (P.pos i 0)
    rw [mul_assoc,P.Rc,P.Kc]
    exact H.rem.loser i hi

def deep (P : Board ι) (Z : Finset ι) :=
  (P.d+1) * (P.G \ Z).card ≤ P.s 1

def atCut (P : Board ι) (Z : Finset ι) :=
  ∃ t X, P.Cut t X ∧ P.d * (P.G \ Z).card + (uppers X).card < P.s 1 ∧
    P.s 1 < (P.d+1) * (P.G \ Z).card

theorem Input.outcomes [Nonempty ι] (H : P.Input Z p) :
    Solvable P.v P.s ∨ P.jump ∨ P.deep Z ∨ P.atCut Z :=
  alternative H.sectionAt (H.rem.nonempty 1)

theorem Input.forced_jump [Nonempty ι] (H : P.Input Z p)
    (low : P.s 1 ≤ P.d * (P.G \ Z).card) :
    Solvable P.v P.s ∨ P.jump := by
  rcases H.outcomes with sol | event | large | ⟨_,_,_,cut,_⟩
  · exact Or.inl sol
  · exact Or.inr event
  · unfold deep at large
    rw [Nat.succ_mul] at large
    have em : (P.G \ Z).card = 0 := by omega
    rw [em,mul_zero] at low
    exact ((not_le.mpr (H.rem.nonempty 1)) low).elim
  · omega

end Board

/-- These are construction obligations, not additional axioms. -/
def CloseEvents (ι : Type) [Fintype ι] [DecidableEq ι] :=
  ∀ (P : Board ι) Z p, P.Input Z p → P.jump → Solvable P.v P.s

def CloseDeep (ι : Type) [Fintype ι] [DecidableEq ι] :=
  ∀ (P : Board ι) Z p, P.Input Z p → P.deep Z → Solvable P.v P.s

def CloseCut (ι : Type) [Fintype ι] [DecidableEq ι] :=
  ∀ (P : Board ι) Z p, P.Input Z p → P.atCut Z → Solvable P.v P.s

variable [Nonempty ι]

theorem canonical_of_sweep (events : CloseEvents ι) (deep : CloseDeep ι) (cut : CloseCut ι) :
    Canonical ι := by
  intro U r k s G Z d p w hu rem mix hd big
  let P : Board ι := ⟨w,s,G,d,rem.pos,rem.group,rem.other,rem.depth,rem.nonempty 2,rem.small⟩
  have H : P.Input Z p := ⟨⟨U,r,k,hu,rfl⟩,rem,mix,hd,big⟩
  rcases H.outcomes with h|h|h|h
  · exact h
  · exact events P Z p H h
  · exact deep P Z p H h
  · exact cut P Z p H h

theorem sweep_iff :
    ThreeTypesWithZeros ι ↔ CloseEvents ι ∧ CloseDeep ι ∧ CloseCut ι := by
  constructor
  · intro all
    exact ⟨fun P _ _ _ _ => all _ _ (positive_nonnegative P.pos),
      fun P _ _ _ _ => all _ _ (positive_nonnegative P.pos),
      fun P _ _ _ _ => all _ _ (positive_nonnegative P.pos)⟩
  · rintro ⟨a,b,c⟩
    exact canonical_suffices (canonical_of_sweep a b c)

theorem requested_of_sweep (events : CloseEvents ι) (deep : CloseDeep ι) (cut : CloseCut ι) :
    Requested ι := requested_of_canonical (canonical_of_sweep events deep cut)

end EFX
