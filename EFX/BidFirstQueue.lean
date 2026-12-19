import EFX.BidFirstSource
import EFX.BidFirstRestore

/-! Repeated additions of B to a source. Non-C positions may change hands.
A source containing C permits an append at any bare C, even outside F. -/
noncomputable section
namespace EFX.Board.BidFirst
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j : ι}

variable {F : Finset ι} {D : ℕ → Bundle → Prop} {low : ι → ℝ}
variable {m T : ℕ} {Y : Allocation ι} {u b : ι}

def bare (x : Bundle) : ℕ := if x = cb 0 then 1 else 0
def remaining (Y : Allocation ι) : ℕ := ∑ u, bare (Y u)

structure Policy (P : Board ι) (F : Finset ι) (D : ℕ → Bundle → Prop)
    (low : ι → ℝ) (T : ℕ) : Prop where
  live : F.Nonempty
  side : ∀ u ∈ F, u ∉ P.G
  one : ∀ u, P.R u ≤ low u
  title : ∀ u ∉ F, P.K u ≤ low u
  persist : ∀ m < T, ∀ w, D m w → D (m+1) w
  increase : ∀ m < T, ∀ w, D m w → D (m+1) (w + single 1)
  pair : ∀ m < T, ∀ w, D m w → w 2 = 0
  outside : ∀ m < T, ∀ w, D m w → ∀ u ∉ F, Safe P u (low u) (w + single 1)

structure Queue (P : Board ι) (F : Finset ι) (D : ℕ → Bundle → Prop)
    (low : ι → ℝ) (T m : ℕ) (Y : Allocation ι) : Prop where
  paid : ∀ u, low u ≤ bill P u (Y u)
  safe : ∀ u v, Safe P u (bill P u (Y u)) (Y v)
  active : ∀ u ∈ F, D m (Y u) ∨ ∃ y, Y u = cb y
  left : T ≤ remaining Y + m

omit [DecidableEq ι] in
theorem plus_b (P : Board ι) (u : ι) (w : Bundle) :
    bill P u (w + single 1) = bill P u w + P.rho u := by
  simp [bill,single]
  ring

theorem cb_step (y : ℕ) : cb y + single 1 = cb (y+1) := by
  unfold cb triple
  rw [parcel_succ y 1]
  ac_rfl

theorem ab_step (x y : ℕ) : ab x y + single 1 = ab x (y+1) := by
  unfold ab triple
  rw [parcel_succ]
  ac_rfl

omit [DecidableEq ι] in
theorem source_step {w : Bundle} (f : u ∉ P.G) (pair : w 2 = 0)
    (le : bill P u w ≤ bill P u (Y u)) : Safe P u (bill P u (Y u)) (w + single 1) := by
  unfold Safe
  rw [plus_b]
  refine ⟨add_le_add le (P.rho_le _),?_⟩
  intro p hp
  rcases labels.cover p with rfl | rfl | rfl
  · exact add_le_add le (rhoF f)
  · simpa [row] using add_le_add le (le_refl (P.rho u))
  simp [pair,single] at hp

namespace Queue
variable (Q : Queue P F D low T m Y)
include Q

theorem raise (L : Policy P F D low T) (lt : m < T)
    (b : ι) (ok : ∀ u, Safe P u (bill P u (Y u)) (Y b + single 1))
    (inside : b ∈ F → D (m+1) (Y b + single 1) ∨ ∃ y, Y b + single 1 = cb y) :
    Queue P F D low T (m+1) (give Y 1 b) := by
  have up (u : ι) : bill P u (Y u) ≤ bill P u (give Y 1 b u) := by
    by_cases e : u = b
    · subst u
      rw [give,if_pos rfl,plus_b]
      exact le_add_of_nonneg_right (P.rho_pos _).le
    rw [give,if_neg e]
  refine ⟨fun u => (Q.paid u).trans (up u),?_,?_,?_⟩
  · intro u v
    apply Safe.mono _ (up u)
    by_cases e : v = b
    · subst v
      rw [give,if_pos rfl]
      exact ok u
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

theorem permute (π : Equiv.Perm ι) (fix : ∀ u ∉ F, π u = u)
    (up : ∀ u, bill P u (Y u) ≤ bill P u (Y (π u))) :
    Queue P F D low T m (Y ∘ π) := by
  refine ⟨fun u => (Q.paid u).trans (up u),fun u v => (Q.safe u (π v)).mono (up u),?_,?_⟩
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
    ∃ b, Queue P F D low T (m+1) (give Y 1 b) := by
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
    ∃ X, Queue P F D low T (m+1) X ∧ supply X = supply Y + single 1 := by
  obtain ⟨π,fix,up,b,hb,pay⟩ := source F L.live (fun u v => bill P u (Y v))
  obtain ⟨k,W⟩ := (Q.permute π fix up).serve L lt hb pay
  refine ⟨_,W,?_⟩
  have e : supply (Y ∘ π) = supply Y := by
    funext p
    exact Equiv.sum_comp π (fun u => Y u p)
  rw [supply_give,e]

end Queue

theorem distribute (L : Policy P F D low T) (Q : Queue P F D low T 0 Y) :
    ∃ Z, supply Z = supply Y + parcel T 1 ∧ ∀ u v, Safe P u (bill P u (Z u)) (Z v) := by
  have steps (s : ℕ) (le : s ≤ T) :
      ∃ X, Queue P F D low T s X ∧ supply X = supply Y + parcel s 1 := by
    induction s with
    | zero => exact ⟨Y,Q,by simp⟩
    | succ n ih =>
      obtain ⟨X,q,e⟩ := ih (by omega)
      obtain ⟨Z,k,g⟩ := q.advance L le
      exact ⟨Z,k,by rw [g,e,parcel_succ,add_assoc]⟩
  obtain ⟨Z,w,s⟩ := steps _ le_rfl
  exact ⟨Z,s,w.safe⟩

end EFX.Board.BidFirst
