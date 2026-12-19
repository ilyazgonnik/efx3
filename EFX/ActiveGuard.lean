import EFX.ActiveMenu

/-! Literal comparisons on the original, undiscounted rows. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z n l : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Active
open Dense
variable {B : ι → ℕ} {C : Finset ι} {π S : ι → ℝ} {u k : ι}

structure Guard (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (B : ι → ℕ) (C : Finset ι) (π S : ι → ℝ) : Prop where
  sub : C ⊆ P.G
  copies : C.card = (P.G ∩ owners X).card
  outside : ∀ k ∉ P.G, S k = P.surplus q t h k
  more : ∀ k, net P q t h X a k ≤ S k
  disc : ∀ k ∈ P.G, a ≤ S k
  ordinary : ∀ k ∈ P.G, k ∉ C → q ≤ B k ∧ (B k : ℝ)-a ≤ π k
  mixed : ∀ k ∈ C, h + B k ≤ π k
  own : ∀ k ∈ P.G, BidFirst.bill P k (activeBase B C k) = π k + S k
  demand : ∀ u ∈ P.G, ∀ k ∈ P.G,
    (B k : ℝ)*P.rho u + (flag C k : ℝ)*max 1 (P.K u) ≤ π k + S u
  ord_cap : ∀ k ∈ P.G, k ∉ C → B k ≤ q+2
  mix_cap : ∀ k ∈ C, B k ≤ 1
  upper : ∀ k ∈ P.G, B k = q+2 → ∀ u ∈ P.G, ((q : ℝ)+1)*P.rho u ≤ h + S u

omit [Fintype ι] in
theorem coordsA (C : Finset ι) (B : ι → ℕ) (k : ι) :
    activeBase B C k 0 = 0 := by
  unfold activeBase
  split <;> simp [ab,cb,BidFirst.labels.fst]
omit [Fintype ι] in
theorem coordsB (C : Finset ι) (B : ι → ℕ) (k : ι) :
    activeBase B C k 1 = B k := by
  unfold activeBase
  split <;> simp [ab,cb,BidFirst.labels.snd]
omit [Fintype ι] in
theorem coordsC (C : Finset ι) (B : ι → ℕ) (k : ι) :
    activeBase B C k 2 = flag C k := by
  by_cases c : k ∈ C <;> simp [activeBase,c,ab,cb,BidFirst.labels.thd,flag]

namespace Guard
variable (E : P.Event q t h X i j r) (D : Support P q t h X a)
    (H : Guard P q t h X a B C π S)
include D H

theorem boundF (f : u ∉ P.G) (g : k ∈ P.G) (c : k ∉ C) :
    1 + ((B k : ℝ)-1)*P.rho u ≤ π k + S u := by
  obtain ⟨qb,bp⟩ := H.ordinary k g c
  have qbr : (q : ℝ) ≤ B k := by exact_mod_cast qb
  have low := D.lower u f
  rw [← H.outside u f] at low
  linarith only [low,bp,mul_le_mul_of_nonneg_left (rhoF f) (sub_nonneg.mpr qbr)]

include E
theorem bare (high : (q : ℝ)+1 ≤ h+a) (u k : ι) (g : k ∈ P.G) :
    Safe P u (h + S u) (activeBase B C k) := by
  by_cases c : k ∈ C
  · rw [activeBase,if_pos c]
    apply Safe.mono _ (add_le_add_left (H.more u) h)
    exact cb_safe (H.mix_cap k c) (D.title u) (D.one E u)
  rw [activeBase,if_neg c]
  have up := H.ord_cap k g c
  have pay : ((B k : ℝ)-1)*P.rho u ≤ h + S u := by
    by_cases b : B k = q+2
    · rw [b,Nat.cast_add,Nat.cast_ofNat]
      by_cases gu : u ∈ P.G
      · linarith only [H.upper k g b u gu]
      have low := D.lower u gu
      rw [← H.outside u gu] at low
      linarith only [high,low,rhoF gu]
    have cap : (B k : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (show B k ≤ q+1 by omega)
    linarith only [D.floor E u,H.more u,
      mul_le_mul_of_nonneg_right (show (B k : ℝ)-1 ≤ q by linarith only [cap]) (P.rho_pos u).le,
      mul_le_mul_of_nonneg_left (P.rho_le u) (Nat.cast_nonneg q (α := ℝ))]
  exact ab_safe (fun a => by omega) (by rw [Nat.cast_zero]; linarith only [pay])

theorem raised (u k : ι) (g : k ∈ P.G) :
    (B k : ℝ)*P.rho u + (flag C k : ℝ)*max 1 (P.K u) ≤ π k + S u ∧
    (0 < B k → 1 + ((B k : ℝ)-1)*P.rho u + (flag C k : ℝ)*P.K u ≤ π k + S u) := by
  by_cases gu : u ∈ P.G
  · have s := H.demand u gu k g
    exact ⟨s,fun _ => by
      linarith only [s,rhoG gu,mul_le_mul_of_nonneg_left (le_max_right 1 (P.K u))
        (Nat.cast_nonneg (flag C k) (α := ℝ))]⟩
  by_cases c : k ∈ C
  · have ht := H.mixed k c
    have title := D.title u
    have nn := D.nn u
    have more := H.more u
    have price : max 1 (P.K u) ≤ h + S u := by
      apply max_le <;> linarith only [E.floor,P.unit,more,title,nn]
    have cheap := mul_le_mul_of_nonneg_left (rhoF gu) (Nat.cast_nonneg (B k) (α := ℝ))
    rw [show flag C k = 1 by simp [flag,c],Nat.cast_one]
    refine ⟨by linarith only [price,cheap,ht],?_⟩
    intro pos
    have one : (1 : ℝ) ≤ B k := by exact_mod_cast pos
    linarith only [title,more,ht,mul_le_mul_of_nonneg_left (rhoF gu) (sub_nonneg.mpr one)]
  rw [show flag C k = 0 by simp [flag,c],Nat.cast_zero]
  have b := H.boundF D gu g c
  exact ⟨by linarith only [b,rhoF gu],fun _ => by linarith only [b]⟩

theorem step (u k : ι) (g : k ∈ P.G) (x : ℕ) :
    Safe P u (π k + (x : ℝ) + S u) (activeBase B C k + parcel (x+1) 0) := by
  obtain ⟨b,f⟩ := H.raised E D u k g
  have ord := mul_le_mul_of_nonneg_left (le_max_right 1 (P.K u))
    (Nat.cast_nonneg (flag C k) (α := ℝ))
  simp only [Safe,BidFirst.bill,Pi.add_apply,coordsA,coordsB,coordsC]
  simp [parcel]
  refine ⟨by linarith only [P.one_R u,b,ord],?_⟩
  intro l hl
  rcases BidFirst.labels.cover l with rfl|rfl|rfl
  · simp [row]
    linarith only [b,ord]
  · have pos : 0 < B k := by simpa [parcel,coordsB] using hl
    simp [row]
    linarith only [f pos]
  · have pos : 0 < flag C k := by simpa [parcel,coordsC] using hl
    have e : flag C k = 1 := le_antisymm (flag_le _ _) pos
    rw [e,Nat.cast_one] at b ⊢
    simp [row]
    linarith only [b,le_max_left (1 : ℝ) (P.K u)]

theorem menu (high : (q : ℝ)+1 ≤ h+a) : P.ActiveMenu q t h X a B C π S :=
  ⟨H.sub,H.copies,H.outside,H.more,H.disc,H.ordinary,H.mixed,H.own,H.bare E D high,H.step E D⟩

end Guard
end Active
end EFX.Board
