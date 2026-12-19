import EFX.MinimalSteps
import EFX.NoDiscountControls

/-! A single attained rise of the F bid suffices for every larger A stock. -/
noncomputable section
namespace EFX.Board.Minimal
open Dense BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r y d M n : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j b u v : ι}
variable {B : ι → ℕ} {C Z V : Finset ι} {π σ : ι → ℝ}

variable {x : ι → ℕ} {U : Finset ι} {m z e : ℕ} {l w : ℝ}

def budget (P : Board ι) (X : ι → Jump.Pick) (h : ℝ) (π : ι → ℝ) (m : ℕ) :=
  Fcost P X h m + amount P.G π (start h m)

namespace Rise
variable (R : Rise P q t h X i j r a B C π σ y d β)
include R

theorem interval (low : budget P X h π m ≤ n) (high : n < budget P X h π (m+1)) :
    Reach P B y d n := by
  have counts := parts P X
  have pos := R.ordinary_pos
  unfold budget at low high
  rw [show start h (m+1) = start h m + 1 by simp [start,add_assoc],
    show Fcost P X h (m+1) = Fcost P X h m + P.Gᶜ.card by
      simp [Fcost,Nat.mul_succ,add_assoc]] at high
  by_cases c : n ≤ Fcost P X h m + tit P X + amount P.G π (start h m)
  · let k := n - (Fcost P X h m + amount P.G π (start h m))
    have e := R.titles m (n := k) (by unfold k; omega)
    convert e using 1
    unfold k; omega
  by_cases g : n ≤ Fcost P X h m + tit P X + amount P.G π (stop h m a β)
  · let k := n - (Fcost P X h m + tit P X)
    have e := R.before m (n := k) (by unfold k; omega) (by unfold k; omega)
    convert e using 1
    unfold k; omega
  by_cases f : n < Fcost P X h m + P.Gᶜ.card + amount P.G π (stop h m a β)
  · let k := n - (Fcost P X h m + tit P X + amount P.G π (stop h m a β))
    rcases lt_or_ge β 0 with neg|nonneg
    · have e := R.small_reach neg m (n := k-1) (by unfold k; omega)
      convert e using 1
      unfold k; omega
    have e := R.other m (n := k) (by unfold k; omega) nonneg
    convert e using 1
    unfold k; omega
  by_cases c2 : n ≤ Fcost P X h m + (P.Gᶜ.card-1) + amount P.G π (mid h m a β)
  · let k := n - (Fcost P X h m + (P.Gᶜ.card-1))
    have posβ : 0 ≤ β := by
      by_contra! e
      rw [R.stop_neg e m] at f
      omega
    have e := R.between m posβ (n := k) (by unfold k; omega) (by unfold k; omega)
    convert e using 1
    unfold k; omega
  let k := n - (Fcost P X h m + P.Gᶜ.card)
  have e := R.after m (n := k) (by unfold k; omega) (by unfold k; omega)
  convert e using 1
  unfold k; omega

theorem all_from (lo : P.activeCost h X π ≤ n) : Reach P B y d n := by
  have b0 : budget P X h π 0 = P.activeCost h X π := by
    simp [budget,Fcost,amount,start,activeCost]
  let S := (Finset.range (n+1)).filter (fun m => budget P X h π m ≤ n)
  have p : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_trans b0.le lo⟩
  obtain ⟨m,e,last⟩ := Finset.exists_max_image S id ⟨0,p⟩
  apply R.interval (Finset.mem_filter.mp e).2
  by_contra! bad
  have cp : 1 ≤ P.Gᶜ.card := Finset.card_pos.mpr ⟨j,Finset.mem_compl.mpr R.toEvent.outside⟩
  have le : m+1 ≤ P.Gᶜ.card*(m+1) := Nat.le_mul_of_pos_left _ cp
  have sm : m+1 < n+1 := by unfold budget Fcost at bad; omega
  have : m+1 ≤ m := last _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr sm,bad⟩)
  omega

end Rise

theorem solve {l b : ℕ} (E : P.Event q t h X i j r) (A : P.ActiveMenu q t h X a B C π σ)
    (ann : 0 ≤ a) (pos : 0 < n) (yp : 0 < y) (lower : P.bidH q t h (y-1) ≤ target h n)
    (upper : target h n ≤ P.bidH q t h y) (strong : controls P q t h X a (y+1))
    (rem : r = y+l*P.G.card+b) (bp : 1 ≤ b) (bsum : (∑ u ∈ P.G, B u) = Jump.B P.G q X + b)
    (cap : P.activeCost h X π + l*P.Gᶜ.card ≤ P.s 0+n) : Solvable P.v P.s := by
  let β := P.bidH q t h y - n
  have R : Rise P q t h X i j r a B C π σ y n β := by
    refine ⟨A,E,ann,by have := E.bound; omega,yp,pos,?_,?_,?_,?_⟩
    · unfold target at lower; linarith only [lower]
    · unfold target at upper; linarith only [upper]
    · unfold β; ring
    intro u g
    linarith only [A.more u,strong.strong E (Nat.lt_succ_self _) g]
  obtain ⟨Y,ac,bc,cc,safe⟩ := R.all_from (n := P.s 0 + n - l*P.Gᶜ.card) (by omega)
  apply close (l := l) (Y := Y) _ _ cc safe
  · omega
  rw [bc,bsum,E.book.stock]
  omega

end EFX.Board.Minimal

