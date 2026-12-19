import EFX.LadderWindow

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


/-- The bidder can be an ordinary F agent, or the original bidder who
passes its C to the marginal agent. -/
structure Bidder (L : P.Ladder q t h X i j r a p d) (m : ℕ) (b : ι) (y : ℕ) : Prop where
  out : b ∉ P.G
  extra : L.height+1 ≤ y
  room : y < r
  pays : (L.height : ℝ) + L.net b ≤ y*P.rho b
  acceptable : ∀ u ∈ L.others b, ((y : ℝ)-1)*P.rho u ≤ L.height
  mass : (L.height : ℝ) ≤ y*L.gamma
  bare : (q : ℝ)*P.rho b ≤ m - (L.height : ℝ) + y*P.rho b

variable {m : ℕ}
include L

theorem bidder (pos : 0 < L.omega) (sm : L.startM ≤ m) :
    ∃ b y, L.Bidder m b y := by
  obtain ⟨b,mem,mx⟩ := Finset.exists_max_image L.fset P.rho ⟨j,L.nonempty⟩
  by_cases big : (L.height : ℝ) ≤ ((r : ℝ)-1)*P.rho b
  · have rho := P.rho_pos b
    have strict : P.rho b < 1 := (L.maximum mem).trans_lt (by linarith only [L.phase.2,pos])
    let y := max 1 ⌈(L.height : ℝ)/P.rho b⌉₊
    have ylow : 1 ≤ y := le_max_left _ _
    have ytop : y ≤ r-1 := by
      apply max_le (by have := L.many; omega)
      rw [Nat.ceil_le,div_le_iff₀ rho,Nat.cast_sub L.pos,Nat.cast_one]
      exact big
    have yp : (0 : ℝ) < y := by exact_mod_cast ylow
    have bound : (L.height : ℝ) ≤ y*P.rho b := by
      rw [← div_le_iff₀ rho,← Nat.ceil_le]
      exact le_max_right _ _
    have z : (L.height : ℝ) < y := bound.trans_lt (mul_lt_of_lt_one_right yp strict)
    have nat : L.height < y := by exact_mod_cast z
    have del : ((y : ℝ)-1)*P.rho b ≤ L.height := by
      by_cases eq : y = 1
      · simp [eq]
      have le : (y : ℝ) < L.height / P.rho b + 1 := by
        have e : y = ⌈(L.height : ℝ)/P.rho b⌉₊ :=
          max_eq_right (by unfold y at eq; by_contra! h; exact eq (max_eq_left h.le))
        rw [e]
        exact Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) rho.le)
      exact ((lt_div_iff₀ rho).mp (by linarith only [le] :
        (y : ℝ)-1 < L.height / P.rho b)).le
    refine ⟨b,y,Finset.mem_compl.mp (Finset.mem_sdiff.mp mem).1,nat,by omega,
      by simpa only [L.fzero mem,add_zero] using bound,?_,?_,?_⟩
    · intro u g
      have one : (1 : ℝ) ≤ y := by exact_mod_cast ylow
      exact (mul_le_mul_of_nonneg_left (mx u (L.other_f g)) (sub_nonneg.mpr one)).trans del
    · exact bound.trans (mul_le_mul_of_nonneg_left (L.maximum mem) yp.le)
    · linarith only [bound,L.start_bare pos sm mem]
  have bound := L.height_bound pos
  refine ⟨d,r-1,L.donor,by omega,by omega,?_,?_,?_,?_⟩
  · rw [Nat.cast_sub L.pos,Nat.cast_one]
    linarith only [L.donor_eq,L.p_eq,pos]
  · intro u g
    rw [Nat.cast_sub L.pos,Nat.cast_one]
    have e := mul_le_mul_of_nonneg_left (mx u (L.other_f g)) L.less.le
    linarith only [e,P.rho_pos u,not_le.mp big]
  · rw [Nat.cast_sub L.pos,Nat.cast_one,L.gamma_eq]
    linarith only [L.p_eq,pos]
  · rw [Nat.cast_sub L.pos,Nat.cast_one]
    have l := Nat.cast_le (α := ℝ) |>.mpr (L.start_height pos sm)
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub L.bound,Nat.cast_one] at l
    have nn : 0 ≤ (q : ℝ)-r+1 := by linarith only [L.atLeast]
    linarith only [l,mul_nonneg nn (sub_nonneg.mpr (L.outer L.donor))]

end Ladder
end EFX.Board
