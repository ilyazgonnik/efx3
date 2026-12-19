import EFX.Beyond
import EFX.RoundedEnd
import EFX.PromotePrice
import EFX.SecondData

noncomputable section
namespace EFX.Board
open Selection BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n y : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

/-- A single choice of mode is used for all further inequalities. -/
structure Phase (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (a p : ℝ) (d : ι) (α : ℝ) : Prop where
  H : P.Beyond q t h X i j r a p d
  M : Mode P q t h X i j r α
  price : (α=a ∧ P.s 0 < P.originalCost q t h X) ∨ (α=0 ∧ P.originalCost q t h X ≤ P.s 0)
  high : (q:ℝ)+1 ≤ h+α
  round : ∀ u ∉ P.G, ell q h α ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u

namespace Phase
variable (D : P.Phase q t h X i j r a p d α)
include D

theorem above : (q:ℝ) < h :=
  lt_of_le_of_ne D.M.toEvent.book.base_le
    ((D.M.toEvent.regular D.H.tinted).nonint q).symm

theorem choice : α=0 ∨ P.s 0 < P.originalCost q t h X :=
  D.price.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

theorem eq : α=0 ∨ α=a :=
  D.price.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)

theorem frame (V : Selection.Second P q t h X r α l w b m) :
    Shifted.Frame P q t h X i j r α l w b m := by
  refine ⟨D.M.toEvent,D.M.support,V,D.round,D.H.saving ?_⟩
  rcases D.eq with e|e
  · rw [e]; exact D.H.disc
  exact e.le

theorem wide : 2 ≤ ⌈h+α-q⌉₊ := by
  have gt : (q:ℝ)+1 < h+α := by
    refine lt_of_le_of_ne D.high ?_
    intro e
    rcases D.eq with zero|eq
    · rw [zero,add_zero] at e
      exact (D.M.toEvent.regular D.H.tinted).nonint (q+1) (by push_cast; exact e.symm)
    rw [eq] at e
    exact D.H.toLadder.fine_height D.H.peak D.H.fine (q+1) (by push_cast; exact e.symm)
  have lt : (1:ℝ) < ↑⌈h+α-q⌉₊ := by linarith only [gt,Nat.le_ceil (h+α-q)]
  exact (show 1 < ⌈h+α-q⌉₊ by exact_mod_cast lt)

theorem lower_present (nz : α ≠ 0) : ∃ v ∈ P.G, X v = some false := by
  have pos : 0 < a := by
    have e := D.eq.resolve_left nz
    exact lt_of_le_of_ne D.H.disc (fun h => nz (e.trans h.symm))
  obtain ⟨v,ev⟩ := D.H.peak.attained
  have g : v ∈ P.G := by
    by_contra f
    linarith only [pos,ev,D.H.top v f]
  refine ⟨v,g,?_⟩
  by_contra bad
  have le := D.H.insideTop v g
  rw [if_neg bad] at le
  linarith only [ev,pos,le]

theorem depth_bound (nz : α ≠ 0) :
    P.s 0 + (⌈h-((q:ℝ)-α)⌉₊+q) < BidFirst.cost P q t h X α + ⌈h⌉₊ := by
  obtain ⟨v,g,c⟩ := D.lower_present nz
  have sub (u : ι) (_hu : u ∈ (Finset.univ : Finset ι)) :
      height P q t h X 0 u + Dense.flag {v} u * (⌈h-((q:ℝ)-α)⌉₊+q) ≤
        height P q t h X α u + Dense.flag {v} u * ⌈h⌉₊ := by
    by_cases e : u = v
    · subst u
      rw [CrossG.height_low g c,CrossG.height_low g c]
      simp only [Dense.flag,Finset.mem_singleton,if_true,one_mul]
      have := base_max D.M.toEvent
      omega
    simp only [Dense.flag,Finset.mem_singleton,if_neg e,zero_mul,add_zero]
    unfold height
    split
    · apply Nat.ceil_mono
      apply sub_le_sub_left
      unfold rate
      split
      · exact sub_le_sub_left D.M.support.disc _
      exact le_rfl
    exact le_rfl
  have sum := Finset.sum_le_sum sub
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,Dense.sum_flag,Finset.card_singleton,one_mul] at sum
  have short := D.choice.resolve_left nz
  rw [← original_cost] at short
  unfold BidFirst.cost at short ⊢
  omega

theorem depth (T : Transfer P q t h X r α l w m) :
    ell q h α = 0 ∨ ell q h α < P.bidD q t h w := by
  rcases eq_or_ne α 0 with e|nz
  · left
    rw [e,ell]
    have hi : (⌈h-((q:ℝ)-0)⌉₊:ℝ)+q ≤ (⌈h⌉₊:ℝ) := by exact_mod_cast base_max D.M.toEvent
    have lo : (⌈h⌉₊:ℝ) ≤ (⌈h-((q:ℝ)-0)⌉₊:ℝ)+q := by
      have le : ⌈h⌉₊ ≤ ⌈h-((q:ℝ)-0)⌉₊+q := by
        apply Nat.ceil_le.mpr
        rw [Nat.cast_add]
        linarith only [Nat.le_ceil (h-((q:ℝ)-0))]
      exact_mod_cast le
    linarith
  right
  have r := D.depth_bound nz
  have cap := T.afford
  have lt : (⌈h-((q:ℝ)-α)⌉₊:ℝ)+q < (⌈h⌉₊:ℝ)+P.bidD q t h w := by
    exact_mod_cast (show ⌈h-((q:ℝ)-α)⌉₊+q < ⌈h⌉₊+P.bidD q t h w by omega)
  unfold ell
  linarith

end Phase

theorem Beyond.phase (H : P.Beyond q t h X i j r a p d) (no : ¬ Solvable P.v P.s)
    (M : Mode P q t h X i j r α) (high : (q:ℝ)+1 ≤ h+α)
    (price : (α=a ∧ P.s 0 < P.originalCost q t h X) ∨ (α=0 ∧ P.originalCost q t h X ≤ P.s 0)) :
    P.Phase q t h X i j r a p d α := by
  refine ⟨H,M,price,high,?_⟩
  intro u f
  rcases price with ⟨e,_⟩|⟨e,_⟩
  · rw [e]; exact H.toLadder.rounded H.peak H.start u f no
  rw [e,ell]
  have hi : (⌈h-((q:ℝ)-0)⌉₊:ℝ)+q ≤ (⌈h⌉₊:ℝ) := by exact_mod_cast base_max M.toEvent
  linarith only [hi,mul_nonneg (Nat.cast_nonneg q (α:=ℝ)) (sub_nonneg.mpr (rhoF f)),
    P.surplus_nn q t h u]

end EFX.Board
