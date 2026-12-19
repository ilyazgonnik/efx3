import EFX.BidFirstMain
import EFX.LadderData

/-! Linking the actual crossing to the ordinary-price ladder. -/
noncomputable section
namespace EFX.Board.Ladder
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r R l n : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}
variable (L : P.Ladder q t h X i j r a p d)
include L

theorem first_support : Support P q t h X a := by
  refine ⟨L.disc,L.slack,?_⟩
  intro u f
  have g := L.lowerF f
  rw [L.outside_net f] at g
  linarith

theorem first_controls (cap : R ≤ r) : controls P q t h X a R := by
  refine ⟨d,L.donor,?_⟩
  intro u g
  have e := L.G g
  change (r : ℝ)*P.rho u ≤ p + BidFirst.net P q t h X a u at e
  rw [mixedBid,P.outside L.donor]
  have own := L.donor_eq
  rw [L.outside_net L.donor] at own
  have inc := mul_le_mul_of_nonneg_left ((rhoF L.donor).trans (rhoG g))
    (sub_nonneg.mpr (show (R : ℝ) ≤ r by exact_mod_cast cap))
  linarith only [e,own,inc]

theorem first_cost : BidFirst.cost P q t h X a = L.fset.card*⌈h⌉₊ + L.extras h := by
  unfold BidFirst.cost extras
  congr 1
  have e : L.gset = Finset.univ.filter (fun u => u ∈ P.G ∧ X u ≠ none) := by
    ext u
    simp [gset]
  rw [e,Finset.sum_filter]
  rfl

theorem first_crossing
    (A : P.s 0 + n = L.fset.card*⌈h⌉₊ + L.extras h + l*P.Gᶜ.card)
    (pos : 0 < n) (rbd : 1 ≤ r - l*P.G.card)
    (reach : reaches P q t h (target h n) (r - l*P.G.card))
    (capacity : ∀ z, 0 < z → reaches P q t h (target h n) z →
        r ≤ z + l*P.G.card + P.s 2) :
    Solvable P.v P.s := by
  exact BidFirst.first L.toEvent L.first_support pos rbd (by omega)
    (by rwa [L.first_cost]) (L.first_controls (Nat.sub_le _ _)) reach capacity

theorem first_target (n : ℕ) (lo : L.finalA < P.s 0)
    (eq : P.s 0 + n = L.fset.card*⌈h⌉₊ + L.extras h) :
    reaches P q t h (target h n) r := by
  have count : (L.fset.card-1)*⌈h⌉₊ + ⌈h⌉₊ = L.fset.card*⌈h⌉₊ := by
    have c := L.cardpos
    rw [← Nat.succ_mul,show (L.fset.card-1).succ = L.fset.card by omega]
  unfold finalA at lo
  have less : n + ⌈h-p⌉₊ < ⌈h⌉₊ := by omega
  have rn : (n : ℝ) + (⌈h-p⌉₊ : ℝ) + 1 ≤ (⌈h⌉₊ : ℝ) := by exact_mod_cast less
  have g := L.donor_eq
  rw [L.outside_net L.donor] at g
  refine ⟨d,L.donor,?_⟩
  unfold target
  linarith only [g,Nat.le_ceil (h-p),rn,P.rho_pos d]

theorem first_regular (lo : L.finalA < P.s 0)
    (hi : P.s 0 < L.fset.card*⌈h⌉₊ + L.extras h) (cap : r ≤ P.s 2 + 1) :
    Solvable P.v P.s := by
  let m := L.fset.card*⌈h⌉₊ + L.extras h - P.s 0
  have eq := Nat.add_sub_of_le hi.le
  exact BidFirst.first (n := m) (R := r) (l := 0) L.toEvent L.first_support
    (Nat.sub_pos_of_lt hi) L.pos (by simp) (by simpa [L.first_cost] using eq)
    (L.first_controls le_rfl) (L.first_target m lo eq) (by intros; omega)

end EFX.Board.Ladder
