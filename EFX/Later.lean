import EFX.FirstMissing
import EFX.PostJump

/-! Necessary conditions for a remaining obstruction, expressed entirely
by stocks, prices and role counts. -/
noncomputable section
namespace EFX
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Board

structure Later (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) : Prop extends P.Event q t h X i j r where
  many : 2 ≤ r
  after : (q+1)*((P.Gᶜ \ owners X).card-1) < P.s 0
  before : ∀ z : ℕ, P.s 1 ≤ (q+1)*(P.G \ owners X).card + z →
    (q+1)*(P.Gᶜ \ owners X).card ≤ P.s 0 + z*(P.Gᶜ \ owners X).card

theorem Event.later {P : Board ι} {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
    (E : P.Event q t h X i j r) (no : ¬ Solvable P.v P.s) :
    P.Later q t h X i j r := by
  have n : r ≠ 1 := by
    intro e
    subst r
    exact no E.first
  have pos := E.pos
  exact ⟨E,by omega,lt_of_not_ge (fun h => no (E.post h)),
    fun _ b => le_of_not_gt (fun a => no (E.book.sparse a b))⟩

end Board

def CloseLater (ι : Type) [Fintype ι] [DecidableEq ι] :=
  ∀ (P : Board ι) Z p q t h X i j r, P.Input Z p → ¬ P.deep Z →
    P.Later q t h X i j r → Solvable P.v P.s

variable [Nonempty ι]

theorem events_of_later (sol : CloseLater ι) : CloseEvents ι := by
  rintro P Z p H ⟨q,t,h,X,i,j,r,E⟩
  by_contra no
  exact no (sol P Z p q t h X i j r H (fun d => no (deep_solved P Z p H d)) (E.later no))

theorem later_iff : ThreeTypesWithZeros ι ↔ CloseLater ι := by
  exact ⟨fun all P _ _ _ _ _ _ _ _ _ _ _ _ => all _ _ (positive_nonnegative P.pos),
    fun sol => events_iff.mpr (events_of_later sol)⟩

theorem requested_of_later (sol : CloseLater ι) : Requested ι :=
  requested_of_events (events_of_later sol)

end EFX
