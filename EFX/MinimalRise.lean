import EFX.MinimalWindow
import EFX.ActiveMenu
import EFX.NoDiscountBid

/-! Numeric bounds and prices for the transition at a single integer bid. -/
noncomputable section
namespace EFX.Board.Minimal
open Dense BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r y d M n : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j b u v : ι}
variable {B : ι → ℕ} {C Z V : Finset ι} {π σ : ι → ℝ}

variable {x : ι → ℕ} {U : Finset ι} {m z e : ℕ} {l w : ℝ}

def M0 (h : ℝ) (m : ℕ) := ⌈h⌉₊ + m
def start (h : ℝ) (m : ℕ) := h + m
def mid (h : ℝ) (m : ℕ) (a β : ℝ) := (M0 h m : ℝ) +
    if 1 ≤ a then β else max 0 β
def stop (h : ℝ) (m : ℕ) (a β : ℝ) :=
    min (M0 h m : ℝ) (mid h m a β)

structure Rise (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (a : ℝ) (B : ι → ℕ) (C : Finset ι) (π σ : ι → ℝ)
    (y d : ℕ) (β : ℝ) : Prop extends P.ActiveMenu q t h X a B C π σ where
  toEvent : P.Event q t h X i j r
  disc_nn : 0 ≤ a
  small : y < q
  positive : 0 < y
  step_pos : 0 < d
  lower : P.bidH q t h (y-1) ≤ (d : ℝ) - (⌈h⌉₊ - h)
  upper : (d : ℝ) - (⌈h⌉₊ - h) ≤ P.bidH q t h y
  matchH : P.bidH q t h y = (d : ℝ) + β
  cover : ∀ u ∈ P.G, (y : ℝ)*P.rho u - σ u ≤ P.bidH q t h y

variable (R : Rise P q t h X i j r a B C π σ y d β)
namespace Rise
include R

theorem outside_net (f : u ∉ P.G) : σ u = net P q t h X a u := by
  rw [R.toActiveMenu.outside u f,netF _ _ _ _ _ f]

theorem nn (u : ι) : 0 ≤ σ u := by
  refine le_trans ?_ (R.more u)
  unfold net
  apply add_nonneg (P.surplus_nn q t h u)
  split
  · exact R.disc_nn
  exact le_rfl

theorem le_y : d ≤ y := by
  have e : (d : ℝ) < y + 1 := by
    linarith only [R.upper,ceilGap R.toEvent,R.toEvent.bidH_le y]
  have : d < y+1 := by exact_mod_cast e
  omega

theorem cap : d ≤ ⌈h⌉₊ :=
  R.le_y.trans (R.small.le.trans (ceilQ R.toEvent))

theorem gap (m : ℕ) : start h m ≤ (M0 h m : ℝ) ∧ (M0 h m : ℝ) < start h m + 1 := by
  simp only [start,M0,Nat.cast_add]
  constructor <;> linarith only [Nat.le_ceil h,ceilGap R.toEvent]

theorem offset (m : ℕ) :
    start h m ≤ (M0 h m : ℝ) + β ∧ (M0 h m : ℝ) + β ≤ start h m + 1 := by
  have b := (R.toEvent.bidH_step (y-1)).2
  rw [Nat.sub_add_cancel R.positive] at b
  simp only [start,M0,Nat.cast_add]
  constructor <;> linarith only [R.lower,R.upper,R.matchH,b]

theorem pre (m : ℕ) : start h m ≤ stop h m a β := by
  unfold stop mid
  apply le_min (R.gap m).1
  split
  · exact (R.offset m).1
  exact (R.offset m).1.trans (add_le_add_left (le_max_right 0 β) _)

theorem post (m : ℕ) : mid h m a β ≤ start h m + 1 := by
  unfold mid
  split
  · exact (R.offset m).2
  rw [add_max,add_zero]
  exact max_le (R.gap m).2.le (R.offset m).2

theorem mid_ge (m : ℕ) : (M0 h m : ℝ) + β ≤ mid h m a β := by
  unfold mid
  apply add_le_add_left
  split
  · exact le_rfl
  exact le_max_right _ _

theorem stop_paid (m : ℕ) (g : u ∈ P.G) : (M0 h m : ℝ) ≤ stop h m a β + σ u := by
  by_cases e : 1 ≤ a
  · linarith only [R.disc u g,e,R.pre m,(R.gap m).2]
  have ht : (M0 h m : ℝ) ≤ mid h m a β := by
    rw [mid,if_neg e]
    exact le_add_of_nonneg_right (le_max_left _ _)
  rw [stop,min_eq_left ht]
  exact le_add_of_nonneg_right (R.nn u)

theorem stop_neg (neg : β < 0) (m : ℕ) : stop h m a β = mid h m a β := by
  rw [stop,min_eq_right]
  unfold mid
  split
  · linarith
  rw [max_eq_left neg.le,add_zero]

theorem prev (f : u ∉ P.G) :
    ((y : ℝ)-1)*P.rho u ≤ (d : ℝ) - (⌈h⌉₊ - h) + σ u := by
  have k := R.toEvent.bidH_ge (y-1) f
  rw [Nat.cast_sub R.positive,Nat.cast_one] at k
  rw [R.toActiveMenu.outside u f]
  linarith only [k,R.lower]

theorem peak : ∃ b ∉ P.G, (y : ℝ)*P.rho b = d + β + σ b := by
  obtain ⟨b,f,k⟩ := R.toEvent.bidH_attained y
  refine ⟨b,f,?_⟩
  rw [R.toActiveMenu.outside b f]
  linarith only [k,R.matchH]

end Rise
end EFX.Board.Minimal

