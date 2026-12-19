import EFX.BidFirstQueue

/-! Additional B copies at ordinary F positions, with fixed outside positions. -/
noncomputable section
namespace EFX.Board.Minimal
open Dense BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r y d M n : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j b u v : ι}
variable {B : ι → ℕ} {C Z V : Finset ι} {π σ : ι → ℝ}

variable {x : ι → ℕ} {U : Finset ι} {m z e : ℕ} {l w : ℝ}

variable {F : Finset ι} {D : ℕ → Bundle → Prop} {low : ι → ℝ} {T : ℕ} {Y : Allocation ι}
structure Work (P : Board ι) (F : Finset ι) (D : ℕ → Bundle → Prop)
    (low : ι → ℝ) (T : ℕ) : Prop where
  live : F.Nonempty
  side : ∀ u ∈ F, u ∉ P.G
  persist : ∀ m < T, ∀ w, D m w → D (m+1) w
  increase : ∀ m < T, ∀ w, D m w → D (m+1) (w + single 1)
  pair : ∀ m < T, ∀ w, D m w → w 2 = 0
  outside : ∀ m < T, ∀ w, D m w → ∀ u ∉ F, Safe P u (low u) (w + single 1)

structure Stage (P : Board ι) (F : Finset ι) (D : ℕ → Bundle → Prop)
    (low : ι → ℝ) (m : ℕ) (Y : Allocation ι) : Prop where
  paid : ∀ u ∉ F, low u ≤ BidFirst.bill P u (Y u)
  safe : ∀ u v, Safe P u (BidFirst.bill P u (Y u)) (Y v)
  active : ∀ u ∈ F, D m (Y u)

theorem Stage.advance (Q : Stage P F D low m Y) (L : Work P F D low T) (lt : m < T) :
    ∃ X, Stage P F D low (m+1) X ∧ supply X = supply Y + single 1 := by
  obtain ⟨π,fix,up,b,hb,pay⟩ := source F L.live (fun u v => BidFirst.bill P u (Y v))
  have mem (v : ι) (p : v ∈ F) : π v ∈ F := by
    by_contra out
    have e := π.injective (fix _ out)
    exact out (e.symm ▸ p)
  have shape := Q.active _ (mem _ hb)
  let Z := give (Y ∘ π) 1 b
  have inc (u : ι) : BidFirst.bill P u (Y u) ≤ BidFirst.bill P u (Z u) := by
    refine (up u).trans ?_
    by_cases e : u = b
    · subst u
      rw [show Z b = Y (π b) + single 1 by simp [Z,give],plus_b]
      exact le_add_of_nonneg_right (P.rho_pos _).le
    simp [Z,give,e]
  refine ⟨Z,⟨fun u p => (Q.paid u p).trans (inc u),?_,?_⟩,?_⟩
  · intro u v
    by_cases e : v = b
    · subst v
      rw [show Z b = Y (π b) + single 1 by simp [Z,give]]
      by_cases k : u ∈ F
      · have ne : u ≠ b ∨ u = b := ne_or_eq _ _
        have h : BidFirst.bill P u (Y (π u)) ≤ BidFirst.bill P u (Z u) := by
          rcases ne with e|e
          · simp [Z,give,e]
          subst u
          rw [show Z b = Y (π b) + single 1 by simp [Z,give],plus_b]
          exact le_add_of_nonneg_right (P.rho_pos _).le
        exact (source_step (Y := Y ∘ π) (L.side _ k) (L.pair _ lt _ shape) (pay _ k)).mono h
      exact (L.outside _ lt _ shape u k).mono ((Q.paid u k).trans (inc u))
    rw [show Z v = Y (π v) by simp [Z,give,e]]
    exact (Q.safe u (π v)).mono (inc u)
  · intro v hv
    by_cases e : v = b
    · subst v
      rw [show Z b = Y (π b) + single 1 by simp [Z,give]]
      exact L.increase _ lt _ shape
    rw [show Z v = Y (π v) by simp [Z,give,e]]
    exact L.persist _ lt _ (Q.active _ (mem _ hv))
  have e : supply (Y ∘ π) = supply Y := by
    funext p
    exact Equiv.sum_comp π (fun u => Y u p)
  rw [show Z = give (Y ∘ π) 1 b from rfl,supply_give,e]

theorem Work.finish (L : Work P F D low T) (Q : Stage P F D low 0 Y) :
    ∃ Z, supply Z = supply Y + parcel T 1 ∧ ∀ u v, Safe P u (BidFirst.bill P u (Z u)) (Z v) := by
  have steps (s : ℕ) (le : s ≤ T) :
      ∃ X, Stage P F D low s X ∧ supply X = supply Y + parcel s 1 := by
    induction s with
    | zero => exact ⟨Y,Q,by simp⟩
    | succ n ih =>
      obtain ⟨X,q,e⟩ := ih (by omega)
      obtain ⟨Z,k,g⟩ := q.advance L le
      exact ⟨Z,k,by rw [g,e,parcel_succ,add_assoc]⟩
  obtain ⟨Z,w,s⟩ := steps _ le_rfl
  exact ⟨Z,s,w.safe⟩

end EFX.Board.Minimal

