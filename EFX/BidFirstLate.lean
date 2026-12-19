import EFX.BidFirstLadder

/-! When several low F positions are needed, all ordinary G deletions
are funded at the preceding integer for F observers. -/
noncomputable section
namespace EFX.Board.BidFirst
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable (L : P.Ladder q t h X i j r a p d)

def lowerFloor (L : P.Ladder q t h X i j r a p d) (u : ι) :=
  (if u ∈ P.G then h else (⌊h⌋₊ : ℝ)) + L.net u

include L

theorem floor_ge : q ≤ ⌊h⌋₊ := Nat.le_floor L.hq
theorem floorR : (q : ℝ) ≤ ⌊h⌋₊ := by exact_mod_cast floor_ge L
theorem omega_lt : L.omega < 1 := by linarith only [L.phase.2,L.gpos]
theorem late_pos (late : h - (⌊h⌋₊ : ℝ) < L.omega) : 0 < L.omega :=
  lt_of_le_of_lt (sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans (P.unit.trans L.floor)))) late

theorem short_depth (late : h - (⌊h⌋₊ : ℝ) < L.omega) : L.height + 1 < r := by
  have e : (L.height : ℝ) + 1 < r := by linarith only [late_pos L late,L.save,L.disc,L.p_eq]
  exact_mod_cast e

theorem late_bid (late : h - (⌊h⌋₊ : ℝ) < L.omega) :
    ∃ z b, z < r ∧ L.height < z ∧ Selected P q t h X a L.height b z := by
  have reach : reaches P q t h (L.height : ℝ) (r-1) := by
    refine ⟨d,L.donor,?_⟩
    rw [Nat.cast_sub (by have := L.many; omega),Nat.cast_one]
    have g := L.donor_eq
    rw [L.outside_net L.donor] at g
    linarith only [g,L.p_eq,late_pos L late]
  obtain ⟨z,b,zr,sel,_⟩ := select (L.first_controls (Nat.sub_le _ _)) reach
    (Nat.cast_nonneg _) (by have := L.many; omega)
  have zr' : z < r := by have := L.many; omega
  have hlt := short_depth L late
  have hr : (L.height : ℝ) + 1 + 1 ≤ (r : ℝ) := by exact_mod_cast hlt
  refine ⟨z,b,zr',?_,sel⟩
  have p1 : p < (r : ℝ) := by linarith only [L.p_eq,omega_lt L,hr]
  have f := sel.donor
  have e : (L.height : ℝ) + L.net b ≤ (z : ℝ)*P.rho b := sel.meets
  have rle := mul_le_mul_of_nonneg_left (rhoF f) (Nat.cast_nonneg z (α := ℝ))
  by_contra! zle
  have zH : (z : ℝ) ≤ L.height := by exact_mod_cast zle
  have eq : P.rho b = 1 := by
    apply le_antisymm (rhoF f)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < z by exact_mod_cast sel.positive)
    linarith only [e,L.net_nn b,zH]
  have g := L.F f
  rw [eq] at g e
  linarith only [e,g,p1,zH]

theorem lower_floor_one (u : ι) : P.R u ≤ lowerFloor L u := by
  by_cases g : u ∈ P.G
  · rw [lowerFloor,if_pos g]
    exact L.first_support.one L.toEvent _
  rw [lowerFloor,if_neg g,P.outside g]
  linarith only [floorR L,L.toEvent.book.one,L.net_nn u]

theorem early_lower (late : h - (⌊h⌋₊ : ℝ) < L.omega)
    (gn : v ∈ P.G) (e : X v = some false)
    (xt : 0 < height P q t h X a v) (f : u ∉ P.G) :
    (height P q t h X a v : ℝ) + ((q : ℝ)-1)*P.rho u ≤ (⌊h⌋₊ : ℝ) + L.net u := by
  have k := height_min gn (show X v ≠ none by simp [e]) xt
  rw [rate,if_pos e] at k
  have a₀ : (height P q t h X a v : ℝ) + L.height + q < (⌊h⌋₊ : ℝ) + r := by
    linarith only [k,late,L.save,L.p_eq]
  have b : height P q t h X a v + L.height + q < ⌊h⌋₊ + r := by exact_mod_cast a₀
  have c : (height P q t h X a v : ℝ) + L.height + q + 1 ≤ (⌊h⌋₊ : ℝ) + r := by
    exact_mod_cast b
  have pay := mul_le_mul_of_nonneg_left (rhoF f) (sub_nonneg.mpr L.atLeast)
  linarith only [c,L.F f,pay,L.p_eq,omega_lt L]

theorem lower_ordinary (late : h - (⌊h⌋₊ : ℝ) < L.omega)
    (u : ι) (g : v ∈ P.G) (n : X v ≠ none) :
    Safe P u (lowerFloor L u) (ab (height P q t h X a v) (bcount P q X v)) := by
  by_cases f : u ∈ P.G
  · rw [lowerFloor,if_pos f]
    exact ordinary_safe L.toEvent L.first_support u g n
  rw [lowerFloor,if_neg f]
  have bound : (height P q t h X a v : ℝ) +
      ((bcount P q X v : ℝ)-1)*P.rho u ≤ (⌊h⌋₊ : ℝ) + L.net u := by
    have qpay := mul_le_mul_of_nonneg_left (rhoF f) (Nat.cast_nonneg q (α := ℝ))
    by_cases x : 0 < height P q t h X a v
    · cases e : X v with
      | none => exact (n e).elim
      | some b =>
        cases b
        · have b : bcount P q X v = q := by simp [bcount,Jump.b,e,g]
          rw [b]; exact early_lower L late g e x f
        · have eq : bcount P q X v = q+1 := by simp [bcount,Jump.b,e,g]
          rw [eq,Nat.cast_add,Nat.cast_one]
          have k := height_min g n x
          rw [rate,if_neg (show X v ≠ some false by simp [e])] at k
          have e' : (height P q t h X a v : ℝ) + q < (⌊h⌋₊ : ℝ)+1 := by
            linarith only [k,L.premium,Nat.lt_floor_add_one h]
          have ib : height P q t h X a v + q < ⌊h⌋₊+1 := by exact_mod_cast e'
          have ib' : (height P q t h X a v : ℝ) + q ≤ (⌊h⌋₊ : ℝ) := by
            exact_mod_cast (Nat.le_of_lt_succ ib)
          linarith only [ib',qpay,L.net_nn u]
    rw [Nat.eq_zero_of_not_pos x,Nat.cast_zero]
    have vq : (bcount P q X v : ℝ) ≤ (q : ℝ)+1 := by exact_mod_cast (b_bounds g n q).2
    linarith only [mul_le_mul_of_nonneg_right vq (P.rho_pos u).le,qpay,floorR L,L.net_nn u]
  apply ab_safe
  · intro _
    linarith only [bound,rhoF f]
  linarith only [bound]

end EFX.Board.BidFirst
