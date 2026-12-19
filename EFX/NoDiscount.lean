import EFX.NoDiscountControls
import EFX.CommonMenu

/-! At or above the original seed cost, the bid crossing can be run with no
discount, losing at most the final step of the interval. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r x y z : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d u : ι}


theorem original_cost (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) :
    cost P q t h X 0 = P.originalCost q t h X := by
  unfold cost originalCost
  congr 1
  have eq : P.G \ owners X = Finset.univ.filter (fun u => u ∈ P.G ∧ X u ≠ none) := by
    ext u
    simp
  rw [eq,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  unfold BidFirst.height
  by_cases g : u ∈ P.G
  · cases e : X u with
    | none => simp
    | some b => cases b <;> simp [g,rate,tag,Sweep.price,e]
  simp [g]

theorem Event.original_paid (E : P.Event q t h X i j r) (budget : P.originalCost q t h X ≤ P.s 0) :
    q*(P.Gᶜ \ owners X).card ≤ P.s 0 := by
  rw [Nat.mul_comm]
  exact le_trans (Nat.mul_le_mul_left _ (ceilQ E)) ((Nat.le_add_right _ _).trans budget)

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)
include L

theorem bidH_offer : p = 1 + P.bidH q t h (r-1) := by
  have many := L.pos
  have bound := L.toEvent.bidH_ge (r-1) L.donor
  rw [Nat.cast_sub (show 1 ≤ r from many),Nat.cast_one] at bound
  have own := L.donor_eq
  rw [L.outside_net L.donor] at own
  obtain ⟨b,f,win⟩ := L.toEvent.bidH_attained (r-1)
  rw [Nat.cast_sub (show 1 ≤ r from many),Nat.cast_one] at win
  have last := L.F f
  rw [L.outside_net f] at last
  linarith only [bound,own,win,last]

theorem discounted_weak (zp : 0 < z) (cap : z ≤ r) (g : u ∈ P.G) :
    (z : ℝ)*P.rho u - L.net u ≤ 1 + P.bidH q t h (z-1) :=
  (L.first_controls cap).weak L.toEvent zp le_rfl g

theorem discounted_strong (cap : z < r) (g : u ∈ P.G) :
    (z : ℝ)*P.rho u - L.net u ≤ P.bidH q t h z :=
  (L.first_controls (le_refl r)).strong L.toEvent cap g

theorem original_controls (budget : P.originalCost q t h X ≤ P.s 0)
    (no : ¬ Solvable P.v P.s)
    (cap : z < r ∨ z ≤ r ∧ ¬∃ u ∈ P.G, X u = some false) :
    controls P q t h X 0 z :=
  L.plain_controls (L.toEvent.original_paid budget) no cap

theorem plain_crossing {l n : ℕ}
    (A : P.s 0 + n = P.originalCost q t h X + l*P.Gᶜ.card)
    (pos : 0 < n) (rbd : 1 ≤ r - l*P.G.card)
    (budget : P.originalCost q t h X ≤ P.s 0)
    (reach : target h n ≤ P.bidH q t h (r - l*P.G.card))
    (capacity : ∀ z, 0 < z → target h n ≤ P.bidH q t h z →
        r ≤ z + l*P.G.card + P.s 2) : Solvable P.v P.s := by
  by_contra no
  have full : 0 < l*P.Gᶜ.card := by omega
  have someG : 0 < P.G.card := Finset.card_pos.mpr ⟨i,L.inside⟩
  have lt : r - l*P.G.card < r := Nat.sub_lt L.pos (Nat.mul_pos (Nat.pos_of_mul_pos_right full) someG)
  exact no (BidFirst.first L.toEvent L.plain_support pos rbd (by omega)
    (by rwa [original_cost]) (L.original_controls budget no (Or.inl lt))
    (L.toEvent.bidH_reaches.mpr reach)
    (fun v vp win => capacity v vp (L.toEvent.bidH_reaches.mp win)))

end Ladder
end EFX.Board
