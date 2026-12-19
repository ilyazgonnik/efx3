import EFX.TransferPlan

noncomputable section
namespace EFX.Board.Selection
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r m : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v : ι}

open Dense
namespace Released
variable {U : Finset ι} (T : Released P q t h X a U)
include T

theorem floorB (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (high : (q:ℝ)+1 ≤ h+a) (g : u ∈ P.G) :
    ((q:ℝ)+1)*P.rho u ≤ BidFirst.bill P u (transfer P q t h X a U u) := by
  linarith only [T.base E g,S.lowG g,high]

theorem interior (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (g : u ∈ P.G) (b : v ∈ P.G) (n : X v ≠ none)
    (pos : 0 < height P q t h X a v) :
    (dropA P q t h X a U v : ℝ) + ((bcount P q X v : ℝ)+1)*P.rho u ≤
      BidFirst.bill P u (transfer P q t h X a U u) + 1 := by
  have pc := S.priceG g b n
  have cnt := T.countR v
  have hi := height_min b n pos
  by_cases mem : v ∈ U
  · rw [flag,if_pos mem,Nat.cast_one] at cnt
    linarith only [pc,cnt,hi,T.base E g]
  rw [flag,if_neg mem,Nat.cast_zero] at cnt
  by_cases src : u ∈ U
  · have rank : (height P q t h X a v : ℝ)+rate q t X a v ≤
        (height P q t h X a u : ℝ)+rate q t X a u :=
      T.top.best u src v (Finset.mem_filter.mpr ⟨b,pos⟩) mem
    have no := T.ordinary src
    rw [transfer,if_neg no,ab_bill,Nat.cast_add,Nat.cast_one]
    have su := T.countR u
    rw [flag,if_pos src,Nat.cast_one] at su
    linarith only [pc,cnt,rank,su,netG E a g no]
  have ownU := T.own E g
  rw [flag,if_neg src,Nat.cast_zero] at ownU
  linarith only [pc,cnt,hi,ownU]

theorem guard (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (high : (q:ℝ)+1 ≤ h+a) (g : u ∈ P.G) (b : v ∈ P.G) :
    Safe P u (BidFirst.bill P u (transfer P q t h X a U u)) (transfer P q t h X a U v) := by
  by_cases c : X v = none
  · nth_rw 2 [transfer]; rw [if_pos c]
    apply cb_safe le_rfl
    · linarith only [S.title u,T.base E g,rhoG g]
    · linarith only [S.one E u,T.base E g,rhoG g]
  nth_rw 2 [transfer]; rw [if_neg c]
  apply ab_safe
  · intro pos
    rw [Nat.cast_add,Nat.cast_one]
    exact T.interior E S g b c (lt_of_lt_of_le pos (Nat.sub_le _ _))
  rw [Nat.cast_add,Nat.cast_one]
  by_cases pos : 0 < height P q t h X a v
  · linarith only [T.interior E S g b c pos,rhoG g]
  have zero : dropA P q t h X a U v = 0 := by simp [dropA,Nat.eq_zero_of_not_pos pos]
  rw [zero,Nat.cast_zero]
  have count : (bcount P q X v : ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast (b_bounds b c q).2
  linarith only [mul_le_mul_of_nonneg_right count (P.rho_pos u).le,T.floorB E S high g]

end Released
end EFX.Board.Selection
