import EFX.BidFirstQueue

/-! Source additions restricted to non-title F positions. All nonparticipating
agents are fixed. The hypotheses are tests on physical bundles. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w y m e l : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Y : Allocation ι} {Z V : Finset ι}

theorem spill (F : Finset ι) (D : ℕ → Bundle → Prop)
    (T : ℕ) (live : F.Nonempty) (side : ∀ u ∈ F, u ∉ P.G)
    (safe : ∀ u v, Safe P u (BidFirst.bill P u (Y u)) (Y v))
    (start : ∀ u ∈ F, D 0 (Y u))
    (step : ∀ m < T, ∀ x, D m x → D (m+1) x ∧ D (m+1) (x + single 1) ∧ x 2 = 0 ∧
      ∀ u ∉ F, Safe P u (BidFirst.bill P u (Y u)) (x + single 1)) :
    ∃ W, supply W = supply Y + parcel T 1 ∧ ∀ u v, Safe P u (BidFirst.bill P u (W u)) (W v) := by
  have go (m : ℕ) (le : m ≤ T) : ∃ W, supply W = supply Y + parcel m 1 ∧
      (∀ u v, Safe P u (BidFirst.bill P u (W u)) (W v)) ∧ (∀ u ∈ F, D m (W u)) ∧
      (∀ u, BidFirst.bill P u (Y u) ≤ BidFirst.bill P u (W u)) := by
    induction m with
    | zero => exact ⟨Y,by simp,safe,start,fun _ => le_rfl⟩
    | succ m ih =>
      obtain ⟨W,sup,fair,active,pay⟩ := ih (by omega)
      obtain ⟨π,fix,weak,b,fb,ok⟩ := source F live (fun u v => BidFirst.bill P u (W v))
      let W' := give (W ∘ π) 1 b
      have fπ (u : ι) (m : u ∈ F) : π u ∈ F := by
        by_contra o
        have e := π.injective (fix _ o)
        exact o (e.symm ▸ m)
      have same (u : ι) (ne : u ≠ b) : W' u = W (π u) := by simp [W',give,ne]
      have eq : W' b = W (π b) + single 1 := by simp [W',give]
      have inc (u : ι) : BidFirst.bill P u (W (π u)) ≤ BidFirst.bill P u (W' u) := by
        by_cases e : u = b
        · subst u
          rw [eq,plus_b]
          exact le_add_of_nonneg_right (P.rho_pos _).le
        rw [same u e]
      have up (u : ι) := (weak u).trans (inc u)
      obtain ⟨_,add,pair,outer⟩ := step m le _ (active _ (fπ b fb))
      refine ⟨W',?_,?_,?_,fun u => (pay u).trans (up u)⟩
      · have e : supply (W ∘ π) = supply W := by
          funext g
          exact Equiv.sum_comp π (fun u => W u g)
        rw [show W' = give (W ∘ π) 1 b from rfl,supply_give,e,sup,parcel_succ,add_assoc]
      · intro u v
        by_cases e : v = b
        · subst v
          rw [eq]
          by_cases f : u ∈ F
          · exact (source_step (Y := W ∘ π) (side u f) pair (ok u f)).mono (inc u)
          exact (outer u f).mono ((pay u).trans (up u))
        rw [same _ e]
        exact (fair u (π v)).mono (up u)
      intro u f
      by_cases e : u = b
      · rw [e,eq]; exact add
      rw [same _ e]
      exact (step m le _ (active _ (fπ u f))).1
  obtain ⟨W,s,f,_⟩ := go _ le_rfl
  exact ⟨W,s,f⟩

end EFX.Board.Selection
