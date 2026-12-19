import EFX.BidFirstPrices

/-! Choose the least positive number of B copies meeting a price target.
The winning bidder is chosen at that integer, not at the endpoint. -/
noncomputable section
namespace EFX.Board.BidFirst
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j : ι}

variable {R z : ℕ} {d : ι} {w : ℝ}

/-- A below-threshold comparison at the preceding integer and the exact winner
at this integer give all mixed-position deletion inequalities. -/
structure Selected (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a w : ℝ) (d : ι) (z : ℕ) : Prop where
  donor : d ∉ P.G
  positive : 0 < z
  meets : w + net P q t h X a d ≤ (z : ℝ)*P.rho d
  prev : ∀ u ∉ P.G, ((z : ℝ)-1)*P.rho u ≤ w + net P q t h X a u
  side : ∀ u ∈ P.G, (z : ℝ)*P.rho u ≤ 1+w + net P q t h X a u

def reaches (P : Board ι) (q : ℕ) (t h : ℝ) (w : ℝ) (z : ℕ) :=
  ∃ d ∉ P.G, w + P.surplus q t h d ≤ (z : ℝ)*P.rho d

def controls (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (R : ℕ) :=
  ∃ b ∉ P.G, ∀ u ∈ P.G,
    (R : ℝ)*P.rho u - net P q t h X a u ≤ P.mixedBid q t h R b

theorem select (bound : controls P q t h X a R) (target : reaches P q t h w R)
    (ww : 0 ≤ w) (pos : 0 < R) :
    ∃ z d, z ≤ R ∧ Selected P q t h X a w d z ∧
      ∀ y, 0 < y → y < z → ¬ reaches P q t h w y := by
  classical
  let B := (Finset.range (R+1)).filter (fun y => 0 < y ∧ reaches P q t h w y)
  have m : R ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),pos,target⟩
  obtain ⟨z,hz,least⟩ := Finset.exists_min_image B id ⟨R,m⟩
  have zle : z ≤ R := least R m
  obtain ⟨_,zp,d,f,met⟩ := Finset.mem_filter.mp hz
  have prev (y : ℕ) (yp : 0 < y) (lt : y < z) : ¬ reaches P q t h w y := by
    intro e
    exact lt.not_ge (least y (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),yp,e⟩))
  have F (u : ι) (uF : u ∉ P.G) :
      ((z : ℝ)-1)*P.rho u ≤ w + net P q t h X a u := by
    rw [netF _ _ _ _ _ uF]
    by_cases e : z = 1
    · subst z
      simpa using add_nonneg ww (P.surplus_nn q t h u)
    have g : ((z-1 : ℕ) : ℝ)*P.rho u < w + P.surplus q t h u :=
      lt_of_not_ge (fun h => prev (z-1) (by omega) (by omega) ⟨u,uF,h⟩)
    rw [Nat.cast_sub (show 1 ≤ z from zp),Nat.cast_one] at g
    exact g.le
  refine ⟨z,d,zle,⟨f,zp,?_,F,?_⟩,prev⟩
  · rwa [netF _ _ _ _ _ f]
  · intro u ug
    obtain ⟨b,bf,Bd⟩ := bound
    have g := Bd u ug
    rw [mixedBid,P.outside bf] at g
    have le : (z : ℝ) ≤ R := by exact_mod_cast zle
    have inc := mul_le_mul_of_nonneg_left ((rhoF bf).trans (rhoG ug)) (sub_nonneg.mpr le)
    have e := F b bf
    rw [netF _ _ _ _ _ bf] at e
    linarith only [e,inc,g]

end EFX.Board.BidFirst
