import EFX.Defs
import Mathlib.Data.Real.Archimedean

/-!
An interval covered by two closed predicates has a common point if its
endpoints lie in different predicates. The proof uses only order completeness.
The finite choice lemma is used for role profiles and marginal agents.
-/
namespace EFX.Interval

def Near (P : ℝ → Prop) (x : ℝ) :=
  ∀ e : ℝ, 0 < e → ∃ y, x-e < y ∧ y < x+e ∧ P y

def Closed (P : ℝ → Prop) := ∀ x, Near P x → P x

variable {P Q : ℝ → Prop}

theorem Near.imp {x : ℝ} (near : Near P x) (f : ∀ y, P y → Q y) : Near Q x := by
  intro e he
  obtain ⟨y,a,b,h⟩ := near e he
  exact ⟨y,a,b,f y h⟩

theorem const (p : Prop) : Closed (fun _ => p) := by
  intro x near
  obtain ⟨_,_,_,h⟩ := near 1 one_pos
  exact h

theorem Closed.conj (p : Closed P) (q : Closed Q) : Closed (fun t => P t ∧ Q t) := by
  intro x n
  exact ⟨p x (n.imp fun _ h => h.1), q x (n.imp fun _ h => h.2)⟩

theorem Closed.disj (p : Closed P) (q : Closed Q) : Closed (fun t => P t ∨ Q t) := by
  intro x n
  by_cases m : Near P x
  · exact Or.inl (p x m)
  unfold Near at m
  push_neg at m
  obtain ⟨a,ha,drop⟩ := m
  right
  apply q
  intro b hb
  obtain ⟨y,u,v,w⟩ := n (min a b) (lt_min ha hb)
  have r := min_le_left a b
  have s := min_le_right a b
  exact ⟨y,by linarith,by linarith,w.resolve_left (drop y (by linarith) (by linarith))⟩

theorem every {α : Type} (A : α → ℝ → Prop) (h : ∀ i, Closed (A i)) :
    Closed (fun x => ∀ i, A i x) := by
  intro x n i
  exact h i x (n.imp fun _ f => f i)

theorem given {p : Prop} (h : p → Closed P) : Closed (fun x => p → P x) := by
  intro x n hp
  exact h hp x (n.imp fun _ f => f hp)

theorem someOf {α : Type} [Fintype α] (A : α → ℝ → Prop) (h : ∀ i, Closed (A i)) :
    Closed (fun x => ∃ i, A i x) := by
  classical
  have aux (S : Finset α) : Closed (fun x => ∃ i ∈ S, A i x) := by
    induction S using Finset.induction_on with
    | empty => simpa using const False
    | @insert a S ha ih =>
      have eq : (fun x => ∃ i ∈ insert a S, A i x) =
          (fun x => A a x ∨ ∃ i ∈ S, A i x) := by
        funext x
        simp
      rw [eq]
      exact (h a).disj ih
  simpa using aux Finset.univ

/-- A bound on variation by the displacement in the parameter. -/
def Slow (f : ℝ → ℝ) :=
  ∀ x y e : ℝ, x-e < y → y < x+e → f x - e < f y ∧ f y < f x + e

theorem flat (a : ℝ) : Slow (fun _ => a) := by
  intro x y e u v
  constructor <;> linarith

theorem linear (a : ℝ) : Slow (fun x => a+x) := by
  intro x y e u v
  constructor <;> linarith

theorem identity : Slow (fun x => x) := by
  intro x y e u v
  exact ⟨u,v⟩

theorem Slow.minimum {f g : ℝ → ℝ} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => min (f x) (g x)) := by
  intro x y e u v
  obtain ⟨a,b⟩ := hf x y e u v
  obtain ⟨c,d⟩ := hg x y e u v
  constructor
  · exact lt_min (lt_of_le_of_lt (sub_le_sub_right (min_le_left _ _) _) a)
      (lt_of_le_of_lt (sub_le_sub_right (min_le_right _ _) _) c)
  · change min (f y) (g y) < min (f x) (g x) + e
    rcases le_total (f x) (g x) with l|l
    · rw [min_eq_left l]
      exact lt_of_le_of_lt (min_le_left _ _) b
    · rw [min_eq_right l]
      exact lt_of_le_of_lt (min_le_right _ _) d

theorem compare {f g : ℝ → ℝ} (hf : Slow f) (hg : Slow g) :
    Closed (fun x => f x ≤ g x) := by
  intro x n
  by_contra! bad
  obtain ⟨y,u,v,h⟩ := n ((f x - g x) / 2) (by linarith)
  have a := (hf _ _ _ u v).1
  have b := (hg _ _ _ u v).2
  linarith

theorem meet {a b : ℝ} (ord : a ≤ b) (p : Closed P) (q : Closed Q)
    (left : P a) (right : Q b) (cover : ∀ t, a ≤ t → t ≤ b → P t ∨ Q t) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ P t ∧ Q t := by
  let S : Set ℝ := {x | a ≤ x ∧ x ≤ b ∧ P x}
  have ha : a ∈ S := ⟨le_rfl,ord,left⟩
  have ne : S.Nonempty := ⟨a,ha⟩
  have bound : BddAbove S := ⟨b,fun _ hx => hx.2.1⟩
  let t := sSup S
  have at' : a ≤ t := le_csSup bound ha
  have tb : t ≤ b := csSup_le ne fun _ hx => hx.2.1
  refine ⟨t,at',tb,p t ?_,?_⟩
  · intro e he
    obtain ⟨x,hx,h⟩ := exists_lt_of_lt_csSup ne (show t-e < t by linarith)
    have xt : x ≤ t := le_csSup bound hx
    exact ⟨x,h,by linarith,hx.2.2⟩
  · rcases tb.eq_or_lt with h|h
    · rw [h]
      exact right
    apply q
    intro e he
    let y := min b (t+e/2)
    have ty : t < y := lt_min h (by linarith)
    have yb : y ≤ b := min_le_left _ _
    have ye : y ≤ t+e/2 := min_le_right _ _
    have ay := at'.trans ty.le
    refine ⟨y,by linarith,by linarith,(cover y ay yb).resolve_left ?_⟩
    exact fun m => (not_le.mpr ty) (le_csSup bound (show y ∈ S from ⟨ay,yb,m⟩))

end EFX.Interval
