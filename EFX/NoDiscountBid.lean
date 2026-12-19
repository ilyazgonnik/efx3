import EFX.BidFirstLadder

/-! The maximum F bid net of its original surplus at each integer quantity. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r x y z : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d u : ι}


def bidH (P : Board ι) (q : ℕ) (t h : ℝ) (z : ℕ) : ℝ :=
  if ne : P.Gᶜ.Nonempty then
    P.Gᶜ.sup' ne (fun b => (z : ℝ)*P.rho b - P.surplus q t h b)
  else 0

namespace Event
variable (E : P.Event q t h X i j r)
include E

theorem bidH_ge (z : ℕ) (f : u ∉ P.G) :
    (z : ℝ)*P.rho u - P.surplus q t h u ≤ P.bidH q t h z := by
  have ne : P.Gᶜ.Nonempty := ⟨j,Finset.mem_compl.mpr E.outside⟩
  rw [bidH,dif_pos ne]
  exact Finset.le_sup' (f := fun b => (z : ℝ)*P.rho b - P.surplus q t h b)
    (Finset.mem_compl.mpr f)

theorem bidH_attained (z : ℕ) :
    ∃ u ∉ P.G, (z : ℝ)*P.rho u - P.surplus q t h u = P.bidH q t h z := by
  have ne : P.Gᶜ.Nonempty := ⟨j,Finset.mem_compl.mpr E.outside⟩
  obtain ⟨u,hu,peak⟩ := Finset.exists_max_image P.Gᶜ
    (fun b => (z : ℝ)*P.rho b - P.surplus q t h b) ne
  have f := Finset.mem_compl.mp hu
  refine ⟨u,f,le_antisymm (E.bidH_ge z f) ?_⟩
  rw [bidH,dif_pos ne]
  exact Finset.sup'_le ne _ peak

theorem bidH_le (z : ℕ) : P.bidH q t h z ≤ z := by
  obtain ⟨b,f,win⟩ := E.bidH_attained z
  have bnd := mul_le_mul_of_nonneg_left (rhoF f) (Nat.cast_nonneg z (α := ℝ))
  linarith only [bnd,win,P.surplus_nn q t h b]

theorem bidH_nn (z : ℕ) : 0 ≤ P.bidH q t h z := by
  have zero := netOrd E 0 E.outside (by simp [E.ordinary])
  rw [netF _ _ _ _ _ E.outside] at zero
  have bnd := E.bidH_ge z E.outside
  rw [zero,sub_zero] at bnd
  exact (mul_nonneg (Nat.cast_nonneg _) (P.rho_pos j).le).trans bnd

theorem bidH_zero : P.bidH q t h 0 = 0 := by
  exact le_antisymm (by simpa using E.bidH_le 0) (E.bidH_nn 0)

theorem bidH_strict (lt : x < y) : P.bidH q t h x < P.bidH q t h y := by
  obtain ⟨b,f,win⟩ := E.bidH_attained x
  rw [← win]
  exact lt_of_lt_of_le (sub_lt_sub_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast lt) (P.rho_pos b)) _) (E.bidH_ge y f)

theorem bidH_inc (le : x ≤ y) : P.bidH q t h x ≤ P.bidH q t h y ∧
    P.bidH q t h y ≤ P.bidH q t h x + ((y : ℝ)-x) := by
  constructor
  · rcases le.eq_or_lt with eq|lt
    · rw [eq]
    exact (E.bidH_strict lt).le
  obtain ⟨b,f,win⟩ := E.bidH_attained y
  have bnd := mul_le_mul_of_nonneg_left (rhoF f)
    (sub_nonneg.mpr (show (x : ℝ) ≤ y by exact_mod_cast le))
  linarith only [win,bnd,E.bidH_ge x f]

theorem bidH_step (z : ℕ) : P.bidH q t h z < P.bidH q t h (z+1) ∧
    P.bidH q t h (z+1) ≤ P.bidH q t h z + 1 := by
  refine ⟨E.bidH_strict (Nat.lt_succ_self _),?_⟩
  simpa using (E.bidH_inc (Nat.le_succ z)).2

theorem bidH_superadd (x y : ℕ) :
    P.bidH q t h x + P.bidH q t h y ≤ P.bidH q t h (x+y) := by
  obtain ⟨b,f,best⟩ := E.bidH_attained x
  obtain ⟨c,g,top⟩ := E.bidH_attained y
  rcases le_total (P.rho b) (P.rho c) with le|le
  · have comp := E.bidH_ge (x+y) g
    rw [Nat.cast_add] at comp
    linarith only [comp,best,top,P.surplus_nn q t h b,
      mul_le_mul_of_nonneg_left le (Nat.cast_nonneg x (α := ℝ))]
  have comp := E.bidH_ge (x+y) f
  rw [Nat.cast_add] at comp
  linarith only [comp,best,top,P.surplus_nn q t h c,
    mul_le_mul_of_nonneg_left le (Nat.cast_nonneg y (α := ℝ))]

theorem bidH_reaches {w : ℝ} : reaches P q t h w z ↔ w ≤ P.bidH q t h z := by
  constructor
  · rintro ⟨b,f,ge⟩
    exact (le_sub_iff_add_le.mpr ge).trans (E.bidH_ge z f)
  intro le
  obtain ⟨b,f,win⟩ := E.bidH_attained z
  exact ⟨b,f,le_sub_iff_add_le.mp (le.trans_eq win.symm)⟩

end Event
end EFX.Board
