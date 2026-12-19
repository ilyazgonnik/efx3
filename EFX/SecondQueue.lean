import EFX.SecondReserve

/-! Under permutations of F, only a fixed G target may call on
the additional cross-group comparison at restoration. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

variable {F : Finset ι} {D : ℕ → Bundle → Prop} {low : ι → ℝ}
variable {T : ℕ} {Y : Allocation ι} {b : ι}

structure Queue (P : Board ι) (l : ℕ) (F : Finset ι) (D : ℕ → Bundle → Prop)
    (low : ι → ℝ) (T m : ℕ) (Y : Allocation ι) : Prop where
  paid : ∀ u, low u ≤ bill P u (Y u)
  safe : ∀ u v, Covered P l u v (bill P u (Y u)) (Y v)
  active : ∀ u ∈ F, D m (Y u) ∨ ∃ y, Y u = cb y
  left : T ≤ remaining Y + m

namespace Queue
variable (Q : Queue P l F D low T m Y)
include Q

theorem raise (L : Policy P F D low T) (lt : m < T)
    (b : ι) (ok : ∀ u, Safe P u (bill P u (Y u)) (Y b + single 1))
    (inside : b ∈ F → D (m+1) (Y b + single 1) ∨ ∃ y, Y b + single 1 = cb y) :
    Queue P l F D low T (m+1) (give Y 1 b) := by
  have up (u : ι) : bill P u (Y u) ≤ bill P u (give Y 1 b u) := by
    by_cases e : u = b
    · subst u
      rw [give,if_pos rfl,plus_b]
      exact le_add_of_nonneg_right (P.rho_pos _).le
    rw [give,if_neg e]
  refine ⟨fun u => (Q.paid u).trans (up u),?_,?_,?_⟩
  · intro u v
    apply Covered.mono _ (up u)
    by_cases e : v = b
    · subst v
      rw [give,if_pos rfl]
      exact Or.inl (ok u)
    rw [give,if_neg e]
    exact Q.safe u v
  · intro v hv
    by_cases e : v = b
    · subst v
      rw [give,if_pos rfl]
      exact inside hv
    rw [give,if_neg e]
    exact (Q.active v hv).imp_left (L.persist _ lt _)
  · have cap (u : ι) (_ : u ∈ Finset.univ) :
        bare (Y u) ≤ bare (give Y 1 b u) + if u = b then 1 else 0 := by
      by_cases e : u = b
      · rw [if_pos e]
        unfold bare
        split <;> omega
      simp [give,e]
    have s : remaining Y ≤ remaining (give Y 1 b) + 1 := by
      simpa [remaining,Finset.sum_add_distrib] using Finset.sum_le_sum cap
    have := Q.left
    omega

theorem permute (L : Policy P F D low T) (π : Equiv.Perm ι) (fix : ∀ u ∉ F, π u = u)
    (up : ∀ u, bill P u (Y u) ≤ bill P u (Y (π u))) :
    Queue P l F D low T m (Y ∘ π) := by
  refine ⟨fun u => (Q.paid u).trans (up u),?_,?_,?_⟩
  · intro u v
    apply Covered.mono _ (up u)
    rcases Q.safe u (π v) with ok|⟨g,pos,ok⟩
    · exact Or.inl ok
    have out : π v ∉ F := fun e => L.side _ e g
    have same := π.injective (fix _ out)
    exact Or.inr ⟨same ▸ g,pos,ok⟩
  · intro u m
    apply Q.active
    by_contra out
    have e := π.injective (fix _ out)
    exact out (e.symm ▸ m)
  · have e : remaining (Y ∘ π) = remaining Y := Equiv.sum_comp π (fun u => bare (Y u))
    rw [e]
    exact Q.left

theorem serve (L : Policy P F D low T) (lt : m < T) (fb : b ∈ F)
    (source : ∀ u ∈ F, bill P u (Y b) ≤ bill P u (Y u)) :
    ∃ b, Queue P l F D low T (m+1) (give Y 1 b) := by
  rcases Q.active b fb with spare | ⟨y,title⟩
  · refine ⟨b,Q.raise L lt b ?_ (fun _ => Or.inl (L.increase _ lt _ spare))⟩
    intro u
    by_cases f : u ∈ F
    · exact source_step (L.side u f) (L.pair _ lt _ spare) (source u f)
    exact (L.outside _ lt _ spare u f).mono (Q.paid u)
  · have pay (u : ι) : P.K u ≤ bill P u (Y u) := by
      by_cases f : u ∈ F
      · have e := source u f
        rw [title,cb_bill] at e
        exact (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg y) (P.rho_pos u).le)).trans e
      exact (L.title _ f).trans (Q.paid u)
    have avail : ∃ k, Y k = cb 0 := by
      by_contra! h
      have e : remaining Y = 0 := by simp [remaining,bare,h]
      have := Q.left
      omega
    obtain ⟨k,e⟩ := avail
    refine ⟨k,Q.raise L lt k ?_ (fun _ => Or.inr ⟨1,by rw [e,cb_step]⟩)⟩
    intro u
    rw [e,cb_step]
    exact cb_safe le_rfl (pay u) ((L.one u).trans (Q.paid u))

theorem advance (L : Policy P F D low T) (lt : m < T) :
    ∃ X, Queue P l F D low T (m+1) X ∧ supply X = supply Y + single 1 := by
  obtain ⟨π,fix,up,b,hb,pay⟩ := source F L.live (fun u v => bill P u (Y v))
  obtain ⟨k,W⟩ := (Q.permute L π fix up).serve L lt hb pay
  refine ⟨_,W,?_⟩
  have e : supply (Y ∘ π) = supply Y := by
    funext p
    exact Equiv.sum_comp π (fun u => Y u p)
  rw [supply_give,e]

end Queue

theorem distribute (L : Policy P F D low T) (Q : Queue P l F D low T 0 Y) :
    ∃ Z, supply Z = supply Y + parcel T 1 ∧ ∀ u v, Covered P l u v (bill P u (Z u)) (Z v) := by
  have steps (s : ℕ) (le : s ≤ T) :
      ∃ X, Queue P l F D low T s X ∧ supply X = supply Y + parcel s 1 := by
    induction s with
    | zero => exact ⟨Y,Q,by simp⟩
    | succ n ih =>
      obtain ⟨X,q,e⟩ := ih (by omega)
      obtain ⟨Z,k,g⟩ := q.advance L le
      exact ⟨Z,k,by rw [g,e,parcel_succ,add_assoc]⟩
  obtain ⟨Z,w,s⟩ := steps _ le_rfl
  exact ⟨Z,s,w.safe⟩

end EFX.Board.BidFirst.Shifted
