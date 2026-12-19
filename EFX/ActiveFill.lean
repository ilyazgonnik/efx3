import EFX.ActiveGuard
import EFX.BidFirstRestore

/-! A minimum-price fill followed by whole layers of favourite A or B. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z n l : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Active
open Dense
variable {B : ι → ℕ} {C : Finset ι} {π S : ι → ℝ} {u k : ι}

theorem heights [Nonempty ι] (π : ι → ℝ) (h : ℝ) (A : ℕ)
    (room : ∑ k, ⌈h - π k⌉₊ ≤ A) :
    ∃ x : ι → ℕ, ∑ k, x k = A ∧ (∀ k, h ≤ π k + (x k : ℝ)) ∧
      ∀ k, 0 < x k → ∀ u, π k + (x k : ℝ) ≤ π u + (x u : ℝ) + 1 := by
  induction A,room using Nat.le_induction with
  | base =>
    have le (k : ι) : h ≤ π k + (⌈h - π k⌉₊ : ℝ) := by linarith only [Nat.le_ceil (h-π k)]
    refine ⟨fun k => ⌈h - π k⌉₊,rfl,le,?_⟩
    intro k pos u
    linarith only [le u,Nat.ceil_lt_add_one (Nat.ceil_pos.mp pos).le]
  | succ n _ ih =>
    obtain ⟨x,count,le,early⟩ := ih
    obtain ⟨v,_,first⟩ := Finset.exists_min_image Finset.univ
      (fun k => π k + (x k : ℝ)) Finset.univ_nonempty
    let y (k : ι) := x k + if k = v then 1 else 0
    have up (k : ι) : π k + (x k : ℝ) ≤ π k + (y k : ℝ) := by
      have : x k ≤ y k := Nat.le_add_right _ _
      exact add_le_add_left (by exact_mod_cast this) _
    refine ⟨y,by simp [y,Finset.sum_add_distrib,count],fun k => (le k).trans (up k),?_⟩
    intro k pos u
    by_cases e : k = v
    · subst k
      have a := (first u (Finset.mem_univ _)).trans (up u)
      rw [show y v = x v + 1 by simp [y],Nat.cast_add,Nat.cast_one]
      linarith only [a]
    have eq : y k = x k := by simp [y,e]
    rw [eq] at pos ⊢
    exact (early k pos u).trans (add_le_add_right (up u) _)

theorem fill [Nonempty ι]
    (own : ∀ k, BidFirst.bill P k (activeBase B C k) = π k + S k)
    (bare : ∀ u k, Safe P u (h + S u) (activeBase B C k))
    (step : ∀ u k, ∀ x : ℕ,
      Safe P u (π k + (x : ℝ) + S u) (activeBase B C k + parcel (x+1) 0))
    (A : (∑ k, ⌈h - π k⌉₊) + l*P.Gᶜ.card ≤ P.s 0)
    (Bs : (∑ k, B k) + l*P.G.card = P.s 1)
    (Cs : C.card = P.s 2) : Solvable P.v P.s := by
  obtain ⟨x,count,le,early⟩ := heights π h (P.s 0 - l*P.Gᶜ.card) (by omega)
  let Y := padded (activeBase B C) 0 x
  have util (u : ι) : BidFirst.bill P u (Y u) = π u + (x u : ℝ) + S u := by
    have e := own u
    unfold BidFirst.bill at e
    simp [Y,padded,BidFirst.bill,parcel]
    linarith only [e]
  apply BidFirst.close (Y:=Y) (l:=l)
  · simp [Y,padded,parcel,supply,coordsA,count]
    omega
  · simpa [Y,padded,parcel,supply,coordsB] using Bs
  · simp [Y,padded,parcel,supply,coordsC,sum_flag,Cs]
  intro u k
  rw [util]
  unfold Y padded
  cases e : x k with
  | zero =>
    simp only [parcel_zero,add_zero]
    exact (bare u k).mono (add_le_add_right (le u) _)
  | succ m =>
    have paid := early k (by omega) u
    rw [e,Nat.cast_succ] at paid
    exact (step u k m).mono (by linarith only [paid])

end Active
end EFX.Board
