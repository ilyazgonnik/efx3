import EFX.BridgeFinish
import EFX.SelectionFinish
import EFX.TintLift
import EFX.LadderEnd

/-! From the original problem to a single price event strictly beyond
the end of the bidder ladder. Any extra layers are selected after
performing the perturbation, so that a change in the identity of the
marginal bidder causes no problem. -/

noncomputable section
namespace EFX
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Board
variable {P : Board ι} {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

structure Beyond (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (a p : ℝ) (d : ι) : Prop
    extends P.Ladder q t h X i j r a p d where
  input : ∃ Z x, P.Input Z x ∧ ¬ P.deep Z
  interior : P.Interior q t h X i j r
  peak : P.Peak q t h r (a+p)
  tinted : P.Tinted
  grid : P.Grid
  fine : P.Fine
  start : toLadder.start ≤ P.s 0
  last : toLadder.endA < P.s 0
  deficit : P.s 0 < toLadder.standardCost →
    toLadder.standardCost - P.s 0 + P.s 2 < r

def RemainingLayers (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (a : ℝ) : Prop :=
  (P.s 0 < P.originalCost q t h X ∧ h+a < (q:ℝ)+1) ∨
  ∃ α : ℝ, ((α=a ∧ P.s 0 < P.originalCost q t h X) ∨
    (α=0 ∧ P.originalCost q t h X ≤ P.s 0)) ∧
    (q:ℝ)+1 ≤ h+α ∧ Selection.Mode P q t h X i j r α ∧ Selection.Residual P q t h X r α

theorem Beyond.remaining (H : P.Beyond q t h X i j r a p d) (no : ¬ Solvable P.v P.s) :
    P.RemainingLayers q t h X i j r a :=
  Selection.frontier H.toLadder H.last (H.toLadder.toEvent.regular H.tinted) H.peak H.grid no

theorem Beyond.saving (H : P.Beyond q t h X i j r a p d) {α : ℝ} (le : α ≤ a) :
    1 + P.bidH q t h (r-1) ≤ (r:ℝ)-α := by
  rw [← H.toLadder.bidH_offer]
  linarith only [le,H.save]

end Board

def CloseFront (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (P : Board ι) q t h X i j r a p d, P.Beyond q t h X i j r a p d →
    P.RemainingLayers q t h X i j r a → Solvable P.v P.s

variable [Nonempty ι]

theorem events_of_front (front : CloseFront ι) : CloseEvents ι := by
  intro P Z x I _
  by_contra bad
  obtain ⟨Q,J,tint,grid,fine,no⟩ := I.refine_grid bad
  have nd : ¬ Q.deep Z := fun d => no (deep_solved Q Z x J d)
  rcases J.outcomes with sol|⟨q,t,h,X,i,j,r,E⟩|large|cut
  · exact no sol
  · have U := E.interior no
    obtain ⟨m,M⟩ := E.peak
    rcases lt_or_ge (Q.s 0) (Q.threshold q X m) with lt|paid
    · exact no (closeLow Q Z x q t h X i j r m J nd U M lt)
    rcases E.enter U.many M paid with sol|⟨a,d,L⟩
    · exact no sol
    have eq : a+(m-a) = m := by ring
    have start : L.start ≤ Q.s 0 := by rwa [L.threshold_eq,eq]
    have last : L.endA < Q.s 0 := lt_of_not_ge fun le => no (L.solve start le)
    have D : Q.Beyond q t h X i j r a (m-a) d :=
      ⟨L,⟨Z,x,J,nd⟩,U,by rwa [eq],tint,grid,fine,start,last,fun hi => L.after_end last hi no⟩
    exact no (front Q q t h X i j r a (m-a) d D (D.remaining no))
  · exact nd large
  exact no (cut_solved Q Z x J cut)

theorem front_iff : ThreeTypesWithZeros ι ↔ CloseFront ι :=
  ⟨fun all P _ _ _ _ _ _ _ _ _ _ _ _ => all _ _ (positive_nonnegative P.pos),
    fun front => events_iff.mpr (events_of_front front)⟩

theorem requested_of_front (front : CloseFront ι) : Requested ι :=
  requested_of_events (events_of_front front)

end EFX
