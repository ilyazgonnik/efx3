import EFX.Quota
import EFX.ClosedCover
import Mathlib.Data.Fintype.Powerset

/-! A moving surcharge on upper C roles. The upper quota is fixed
while the number of C recipients is allowed to vary. -/
noncomputable section
namespace EFX.Quota
open Interval
variable {ι : Type} [DecidableEq ι]
variable {G S U : Finset ι} {e k : ℕ} {R D : ι → ℝ} {a y : ℝ}

def gain (R D : ι → ℝ) (i : ι) := R i - max 0 (D i)
def bid (R D : ι → ℝ) (y : ℝ) (i : ι) := max (R i) (gain R D i + y)

def quotes (G : Finset ι) (R D : ι → ℝ) (e : ℕ) (test : ℕ → Prop) (y : ℝ) :=
  ∃ U S : Finset ι, U.card = e ∧ Top G (bid R D y) U ∧ test S.card ∧ Accept G D y U S

omit [DecidableEq ι] in
theorem slow_bid (R D : ι → ℝ) (i : ι) : Slow (fun y => bid R D y i) := by
  intro x y r u v
  change bid R D x i - r < bid R D y i ∧ bid R D y i < bid R D x i + r
  unfold bid
  have e : 0 < r := by linarith
  have A := le_max_left (R i) (gain R D i + x)
  have B := le_max_right (R i) (gain R D i + x)
  have C := le_max_left (R i) (gain R D i + y)
  have E := le_max_right (R i) (gain R D i + y)
  constructor
  · rcases le_total (R i) (gain R D i + x) with l|l
    · rw [max_eq_right l]; linarith only [u,E]
    · rw [max_eq_left l]; linarith only [C,e]
  · apply max_lt <;> linarith only [A,B,v,e]

theorem slow_cost (U : Finset ι) (i : ι) : Slow (fun y => cost U y i) := by
  by_cases h : i ∈ U
  · simpa only [cost,if_pos h] using (show Slow (fun y => y) from identity)
  · simpa only [cost,if_neg h] using flat 0

omit [DecidableEq ι] in
theorem closed_top (G U : Finset ι) (R D : ι → ℝ) :
    Closed (fun y => Top G (bid R D y) U) := by
  have aux : Closed (fun y => ∀ i ∈ U, ∀ j ∈ G, j ∉ U → bid R D y j ≤ bid R D y i) := by
    apply every
    intro i
    apply given
    intro _
    apply every
    intro j
    apply given
    intro _
    apply given
    intro _
    exact Interval.compare (slow_bid R D j) (slow_bid R D i)
  intro x n
  exact ⟨Interval.const _ x (n.imp fun _ h => h.sub),aux x (n.imp fun _ h => h.best)⟩

theorem closed_accept (G U S : Finset ι) (D : ι → ℝ) :
    Closed (fun y => Accept G D y U S) := by
  have take : Closed (fun y => ∀ i ∈ S, cost U y i ≤ D i) := by
    apply every
    intro i
    apply given
    intro _
    exact Interval.compare (slow_cost U i) (flat (D i))
  have leave : Closed (fun y => ∀ i ∈ G, i ∉ S → D i ≤ cost U y i) := by
    apply every
    intro i
    apply given
    intro _
    apply given
    intro _
    exact Interval.compare (flat (D i)) (slow_cost U i)
  intro x n
  exact ⟨Interval.const _ x (n.imp fun _ h => h.sub),
    take x (n.imp fun _ h => h.take),leave x (n.imp fun _ h => h.leave)⟩

variable [Fintype ι]

theorem closed_quotes (G : Finset ι) (R D : ι → ℝ) (e : ℕ) (test : ℕ → Prop) :
    Closed (quotes G R D e test) := by
  unfold quotes
  apply someOf
  intro U
  apply someOf
  intro S
  exact (Interval.const _).conj ((closed_top G U R D).conj
    ((Interval.const _).conj (closed_accept G U S D)))

/-- The C count cannot skip an integer between two supported prices. -/
theorem continuity (ea : e ≤ G.card) (ha : 0 ≤ a)
    (left : quotes G R D e (fun n => k ≤ n) 0)
    (right : quotes G R D e (fun n => n ≤ k) a) :
    ∃ (y : ℝ) (U S : Finset ι), 0 ≤ y ∧ y ≤ a ∧ U.card = e ∧ Top G (bid R D y) U ∧
      S.card = k ∧ Accept G D y U S := by
  have cover (y : ℝ) (_ : 0 ≤ y) (_ : y ≤ a) :
      quotes G R D e (fun n => k ≤ n) y ∨ quotes G R D e (fun n => n ≤ k) y := by
    obtain ⟨U,c,top⟩ := choose G (bid R D y) ea
    rcases le_total k (must G D y U).card with h|h
    · exact Or.inl ⟨U,_,c,top,h,must_accept⟩
    · exact Or.inr ⟨U,_,c,top,h,must_accept⟩
  obtain ⟨y,hy,ya,⟨V,T,cv,B,ht,at'⟩,⟨U,S,cu,A,hs,as'⟩⟩ := meet ha
    (closed_quotes G R D e _) (closed_quotes G R D e _) left right cover
  have low := le_trans (Finset.card_le_card (accept_iff.mp as').1) hs
  have high := le_trans ht (Finset.card_le_card (accept_iff.mp at').2)
  obtain ⟨W,T,c,t,d,h⟩ := interpolate hy B high U A (cu.trans cv.symm) low
  exact ⟨y,W,T,hy,ya,c.trans cv,t,d,h⟩

omit [Fintype ι] in
theorem first (ea : e ≤ G.card) (size : k ≤ S.card)
    (sub : S ⊆ G) (pos : ∀ i ∈ S, 0 ≤ D i) (R : ι → ℝ) :
    quotes G R D e (fun n => k ≤ n) 0 := by
  obtain ⟨U,c,top⟩ := choose G (bid R D 0) ea
  have s : S ⊆ may G D 0 U := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨sub hi,by simpa [cost] using pos i hi⟩
  exact ⟨U,_,c,top,size.trans (Finset.card_le_card s),may_accept⟩

/-- Extend any previously successful upper ordinary set. All new lower
C requests are then contained in the old set of recipients. -/
theorem surcharge [Nonempty ι] (ea : e ≤ G.card) (size : S.card = k)
    (sub : S ⊆ G) (pos : ∀ i ∈ S, 0 ≤ D i)
    (ord : Top G (gain R D) U) (small : U.card ≤ e)
    (lower : ∀ i ∈ G, i ∉ U → i ∉ S → D i ≤ 0) :
    ∃ (y : ℝ) (W T : Finset ι), 0 ≤ y ∧ W.card = e ∧ Top G (bid R D y) W ∧ T.card = k ∧ Accept G D y W T := by
  obtain ⟨V,uv,c,v⟩ := ord.extend small ea
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  let a := max 0 (D i)
  have ge (j : ι) : D j ≤ a := (m j (Finset.mem_univ _)).trans (le_max_right _ _)
  have nn : 0 ≤ a := le_max_left _ _
  have value (j : ι) : bid R D a j = gain R D j + a := by
    apply max_eq_right
    unfold gain
    linarith only [show max 0 (D j) ≤ a from max_le nn (ge j)]
  have t : Top G (bid R D a) V := by
    refine ⟨v.sub,?_⟩
    intro j hj l lg out
    rw [value,value]
    exact add_le_add (v.best j hj l lg out) le_rfl
  have inc : must G D a V ⊆ S := by
    intro j hj
    obtain ⟨jg,h⟩ := Finset.mem_filter.mp hj
    by_contra no
    by_cases mem : j ∈ V
    · rw [cost,if_pos mem] at h
      exact (not_lt.mpr (ge j)) h
    · rw [cost,if_neg mem] at h
      exact (not_lt.mpr (lower j jg (fun e => mem (uv e)) no)) h
  obtain ⟨y,W,T,h,_,cw,top,ct,f⟩ :=
    continuity ea nn (first ea size.ge sub pos R)
      ⟨V,_,c,t,(Finset.card_le_card inc).trans size.le,must_accept⟩
  exact ⟨y,W,T,h,cw,top,ct,f⟩

end EFX.Quota
