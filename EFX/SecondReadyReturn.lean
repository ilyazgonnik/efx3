import EFX.SecondReadyPool

/-! Every F recipient except possibly the original bidder can afford to
give one B back once all agents can pay for C with k+1 copies of B. -/
noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {D : Layout ι} {T : Finset ι} {Y Z : Allocation ι}

def eligible (P : Board ι) (q : ℕ) (t h : ℝ) (Z : Allocation ι) :=
  (holding P Z).filter fun u => base P q t h u + P.rho u ≤ BidFirst.bill P u (Z u)

theorem holding_iff : u ∈ holding P Z ↔ u ∉ P.G ∧ 0 < Z u 1 := by simp [holding]

theorem eligible_iff : u ∈ eligible P q t h Z ↔
    (u ∉ P.G ∧ 0 < Z u 1) ∧ base P q t h u + P.rho u ≤ BidFirst.bill P u (Z u) := by
  rw [eligible,Finset.mem_filter,holding_iff]

def takeB (Z : Allocation ι) (S : Finset ι) (u : ι) :=
  if u ∈ S then erase (Z u) 1 else Z u

variable {S : Finset ι}

omit [Fintype ι] in
theorem take_stock (sub : ∀ u ∈ S, 0 < Z u 1) (u : ι) :
    addB (takeB Z S) S u = Z u := by
  by_cases r : u ∈ S
  · rw [addB,if_pos r,takeB,if_pos r,erased_plus _ _ (sub _ r)]
  rw [addB,if_neg r,takeB,if_neg r]

theorem take_supply (sub : ∀ u ∈ S, 0 < Z u 1) :
    supply (takeB Z S) + parcel S.card 1 = supply Z := by
  rw [← step_stock,funext (take_stock sub)]

omit [DecidableEq ι] in
theorem erase_value {A : Bundle} (pos : 0 < A 1) (P : Board ι) (u : ι) :
    BidFirst.bill P u (erase A 1) = BidFirst.bill P u A - P.rho u := by
  rw [eq_sub_iff_add_eq,← plus_b,erased_plus _ _ pos]

omit [Fintype ι] [DecidableEq ι] in
theorem erase_nonzero {A : Bundle} {g : Good} (h : 0 < erase A 1 g) : 0 < A g := by
  simp only [erase,Pi.sub_apply] at h
  omega

omit [DecidableEq ι] in
theorem safe_erase {A : Bundle} {L : ℝ} (pos : 0 < A 1) (old : Safe P u L A) :
    Safe P u (L-P.rho u) (erase A 1) := by
  rw [Safe,erase_value pos]
  exact ⟨by linarith only [old.1],fun g a => by linarith only [old.2 g (erase_nonzero a)]⟩

theorem safe_take {L : ℝ} (sub : ∀ v ∈ S, 0 < Z v 1) (old : Safe P u L (Z v)) :
    Safe P u L (takeB Z S v) := by
  by_cases r : v ∈ S
  · rw [takeB,if_pos r]
    exact (safe_erase (sub _ r) old).mono (sub_le_self _ (P.rho_pos _).le)
  rw [takeB,if_neg r]
  exact old

omit [DecidableEq ι] in
theorem safe_whole {L : ℝ} {A : Bundle} (f : u ∉ P.G) (plain : A 2 = 0)
    (paid : BidFirst.bill P u A ≤ L + P.rho u) : Safe P u L A := by
  refine ⟨paid.trans (add_le_add le_rfl (P.rho_le u)),?_⟩
  intro g pos
  rcases BidFirst.labels.cover g with rfl|rfl|rfl
  · rw [row,if_pos rfl]
    exact paid.trans (add_le_add le_rfl (rhoF f))
  · simpa [row] using paid
  exact (pos.ne' plain).elim

/-- Obligations on the F side after closing their part of the layer. -/
structure Post (P : Board ι) (D : Layout ι) (q : ℕ) (t h : ℝ)
    (k : ℕ) (Z : Allocation ι) : Prop where
  safe : ∀ u ∉ P.G, ∀ v ∉ P.G, Safe P u (BidFirst.bill P u (Z u)) (Z v)
  outside : ∀ u ∈ P.G, ∀ v ∉ P.G, Safe P u (BidFirst.bill P u (D.base k u)) (Z v)
  floor : ∀ u ∉ P.G, base P q t h u ≤ BidFirst.bill P u (Z u)
  pay : Pay P k Z

namespace Final
variable (H : Final P D q t h d k n T Y) (R : Pool P D k b m Z)
include H

theorem next_cap (lt : n < D.fuel) (L : Rules P D) (Q : State P D k n Y) :
    k+1 ≤ ⌊h⌋₊ := (Q.toTime.next L lt).trans H.limit

theorem minimal (f : u ∉ P.G) : base P q t h u ≤ D.floor u :=
  (le_max_left _ _).trans (H.protect u f)

include R

theorem rest : Post P D q t h k Z :=
  ⟨R.safe,R.outside,fun u f => (H.minimal f).trans (R.paid u f),R.pay⟩

theorem eligible_or (pay : Pay P (k+1) Z) (mem : u ∈ holding P Z)
    (no : u ∉ eligible P q t h Z) :
    u = d ∧ BidFirst.bill P d (Z u) < (⌊h⌋₊ : ℝ) + P.rho d := by
  have f := (holding_iff.mp mem).1
  have low : BidFirst.bill P u (Z u) < base P q t h u + P.rho u :=
    lt_of_not_ge fun ge => no (Finset.mem_filter.mpr ⟨mem,ge⟩)
  have lt : P.K u < h := by
    apply lt_of_not_ge
    intro high
    have g := pay u f
    rw [Nat.cast_succ] at g
    linarith only [low,g,H.price u f high,
      mul_nonneg (Nat.cast_nonneg k (α := ℝ)) (P.rho_pos u).le]
  have eq : u = d := by
    by_contra ne
    have r := H.protect u f
    rw [protectF,if_neg (not_or.mpr ⟨ne,lt.not_ge⟩)] at r
    exact low.not_ge ((le_max_right _ _).trans (r.trans (R.paid u f)))
  rw [base,H.free u f lt,add_zero] at low
  exact ⟨eq,by rwa [← eq]⟩

theorem enough (pay : Pay P (k+1) Z) : m ≤ (eligible P q t h Z).card := by
  have sub : (holding P Z).erase d ⊆ eligible P q t h Z := by
    intro u hu
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hu
    by_contra no
    exact ne (H.eligible_or R pay mem no).1
  have cap := Finset.card_le_card sub
  have cnt := R.count
  by_cases e : d ∈ holding P Z
  · rw [Finset.card_erase_of_mem e] at cap
    omega
  rw [Finset.erase_eq_of_notMem e] at cap
  omega

end Final
end EFX.Board.Selection.Last
