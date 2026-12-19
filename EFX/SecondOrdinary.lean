import EFX.SecondData

/-! The only targets which can need the reserved comparison are the
ordinary G targets. The unshifted estimate uses the previous bid. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

open Selection
variable (L : Frame P q t h X i j r a l w b m)

include L

theorem early_lower
    (gn : v ∈ P.G) (e : X v = some false)
    (xt : 0 < height P q t h X a v) (f : u ∉ P.G) :
    (height P q t h X a v : ℝ) + ((q : ℝ)-1)*P.rho u ≤
      (⌊h⌋₊ : ℝ) + net P q t h X a u + (l : ℝ)*(1-P.rho u) := by
  by_cases zero : l = 0
  · have r_eq : r = w := by simpa [zero] using L.S.stock
    have save := L.save
    rw [r_eq] at save
    have k := height_min gn (show X v ≠ none by simp [e]) xt
    rw [rate,if_pos e] at k
    have a₀ : (height P q t h X a v : ℝ) + b + q < (⌊h⌋₊ : ℝ) + w := by
      linarith only [k,L.late,save]
    have t₀ : height P q t h X a v + b + q < ⌊h⌋₊ + w := by exact_mod_cast a₀
    have t₁ : (height P q t h X a v : ℝ) + b + q + 1 ≤ (⌊h⌋₊ : ℝ) + w := by
      exact_mod_cast t₀
    have pay := mul_le_mul_of_nonneg_left (rhoF f)
      (sub_nonneg.mpr (show (w : ℝ) ≤ q by exact_mod_cast L.width))
    rw [zero,Nat.cast_zero]
    linarith only [t₁,L.F f,pay]
  have ell_ok := L.reserve u f
  rw [ell,L.full,Nat.cast_succ] at ell_ok
  have up := le_mul_of_one_le_left (sub_nonneg.mpr (rhoF f))
    (show (1 : ℝ) ≤ l by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr zero))
  rw [height,if_pos ⟨gn,by simp [e]⟩,rate,if_pos e,netF _ _ _ _ _ f]
  linarith only [up,ell_ok]

theorem lower_ordinary
    (u : ι) (g : v ∈ P.G) (n : X v ≠ none) :
    Covered P l u v (L.low u) (ab (height P q t h X a v) (bcount P q X v)) := by
  by_cases f : u ∈ P.G
  · left
    rw [Frame.low,if_pos f]
    exact ordinary_safe L.toEvent L.first_support u g n
  right
  have pos := L.toEvent.book.depth.trans (b_bounds g n q).1
  refine ⟨g,by simpa [ab,labels.snd] using pos,?_⟩
  rw [Frame.low,if_neg f,P.outside f]
  have posR := mul_nonneg (Nat.cast_nonneg l (α := ℝ)) (sub_nonneg.mpr (rhoF f))
  have bound : (height P q t h X a v : ℝ) +
      ((bcount P q X v : ℝ)-1)*P.rho u ≤ (⌊h⌋₊ : ℝ) + net P q t h X a u + (l : ℝ)*(1-P.rho u) := by
    have qpay := mul_le_mul_of_nonneg_left (rhoF f) (Nat.cast_nonneg q (α := ℝ))
    by_cases x : 0 < height P q t h X a v
    · cases e : X v with
      | none => exact (n e).elim
      | some b =>
        cases b
        · have b : bcount P q X v = q := by simp [bcount,Jump.b,e,g]
          rw [b]; exact early_lower L g e x f
        · have eq : bcount P q X v = q+1 := by simp [bcount,Jump.b,e,g]
          rw [eq,Nat.cast_add,Nat.cast_one]
          have k := height_min g n x
          rw [rate,if_neg (show X v ≠ some false by simp [e])] at k
          have e' : (height P q t h X a v : ℝ) + q < (⌊h⌋₊ : ℝ)+1 := by
            linarith only [k,L.toEvent.premium,Nat.lt_floor_add_one h]
          have ib : height P q t h X a v + q < ⌊h⌋₊+1 := by exact_mod_cast e'
          have ib' : (height P q t h X a v : ℝ) + q ≤ (⌊h⌋₊ : ℝ) := by
            exact_mod_cast (Nat.le_of_lt_succ ib)
          linarith only [ib',qpay,L.net_nn u,posR]
    rw [Nat.eq_zero_of_not_pos x,Nat.cast_zero]
    have vq : (bcount P q X v : ℝ) ≤ (q : ℝ)+1 := by exact_mod_cast (b_bounds g n q).2
    linarith only [mul_le_mul_of_nonneg_right vq (P.rho_pos u).le,qpay,L.floorR,L.net_nn u,posR]
  apply ab_safe
  · intro _
    linarith only [bound,rhoF f]
  linarith only [bound]

end EFX.Board.BidFirst.Shifted
