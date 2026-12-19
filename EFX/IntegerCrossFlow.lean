import EFX.SelectionData

/-! B appends on a live set of A/B positions. The shape certificate
bounds each position's stock; the other observers cannot become sources. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j u x : ι}
variable {W V : Finset ι}

namespace CrossF

variable {z n k l y s : ℕ} {d : ι} {Y : Allocation ι} {Z : Finset ι}

def Shape (M n y s : ℕ) (B : Bundle) :=
  (∃ j ≤ y+s, B = ab (M-n) j) ∨ (∃ j ≤ s, B = ab M j)

theorem Shape.noC {B : Bundle} (sh : Shape m n y s B) : B 2 = 0 := by
  rcases sh with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp [ab,BidFirst.labels.thd]

theorem Shape.next {B : Bundle} (sh : Shape m n y s B) :
    Shape m n y (s+1) B ∧ Shape m n y (s+1) (B + single 1) := by
  rcases sh with ⟨j,le,rfl⟩|⟨j,le,rfl⟩
  · exact ⟨Or.inl ⟨j,by omega,rfl⟩,Or.inl ⟨j+1,by omega,ab_step _ _⟩⟩
  · exact ⟨Or.inr ⟨j,by omega,rfl⟩,Or.inr ⟨j+1,by omega,ab_step _ _⟩⟩

theorem append_all (live : Z.Nonempty) (side : ∀ u ∈ Z, u ∉ P.G)
    (safe : ∀ u v, Safe P u (BidFirst.bill P u (Y u)) (Y v))
    (init : ∀ u ∈ Z, Shape m n y 0 (Y u))
    (out : ∀ u ∉ Z, ∀ B, Shape m n y s B → Safe P u (BidFirst.bill P u (Y u)) B) :
    ∃ A, supply A = supply Y + parcel s 1 ∧
      ∀ u v, Safe P u (BidFirst.bill P u (A u)) (A v) := by
  have steps (p : ℕ) (le : p ≤ s) :
      ∃ A, supply A = supply Y + parcel p 1 ∧ (∀ u ∉ Z, A u = Y u) ∧
        (∀ u ∈ Z, Shape m n y p (A u)) ∧
        ∀ u v, Safe P u (BidFirst.bill P u (A u)) (A v) := by
    induction p with
    | zero => exact ⟨Y,by simp,fun _ _ => rfl,init,safe⟩
    | succ p ih =>
      obtain ⟨A,eq,fix,sh,ok⟩ := ih (by omega)
      obtain ⟨π,stay,up,b,hb,pay⟩ := BidFirst.source Z live
        (fun u v => BidFirst.bill P u (A v))
      have inside (u : ι) (hu : u ∈ Z) : Shape m n y p (A (π u)) := by
        apply sh
        by_contra no
        have e := π.injective (stay _ no)
        exact no (e.symm ▸ hu)
      let B := EFX.give (A ∘ π) 1 b
      have move (u : ι) : BidFirst.bill P u (A (π u)) ≤ BidFirst.bill P u (B u) := by
        by_cases be : u = b
        · simp only [B,EFX.give,if_pos be,plus_b]
          exact le_add_of_nonneg_right (P.rho_pos u).le
        simp [B,EFX.give,be]
      have frozen (u : ι) (hu : u ∉ Z) : B u = Y u := by
        have ne : u ≠ b := fun e => hu (e ▸ hb)
        simp [B,EFX.give,ne,stay u hu,fix u hu]
      have shape (u : ι) (hu : u ∈ Z) : Shape m n y (p+1) (B u) := by
        by_cases be : u = b
        · simpa [B,EFX.give,be] using (inside b hb).next.2
        simpa [B,EFX.give,be] using (inside u hu).next.1
      refine ⟨B,?_,frozen,shape,?_⟩
      · have e : supply (A ∘ π) = supply A := by
          funext t
          exact Equiv.sum_comp π (fun i => A i t)
        simp only [B,supply_give,e,eq,parcel_succ,add_assoc]
      intro u v
      by_cases ve : v = b
      · subst v
        by_cases active : u ∈ Z
        · apply Safe.mono _ (move u)
          simp only [B,EFX.give]
          exact source_step (Y:=A ∘ π) (side u active) (inside b hb).noC (pay u active)
        rw [frozen u active]
        apply out u active
        rcases shape b hb with ⟨j,hj,hj'⟩|⟨j,hj,hj'⟩
        · exact Or.inl ⟨j,by omega,hj'⟩
        · exact Or.inr ⟨j,by omega,hj'⟩
      apply Safe.mono _ ((up u).trans (move u))
      simp only [B,EFX.give,if_neg ve]
      exact ok u (π v)
  obtain ⟨A,sup,_,_,paid⟩ := steps _ le_rfl
  exact ⟨A,sup,paid⟩

end CrossF
end EFX.Board.Selection
