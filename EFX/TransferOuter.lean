import EFX.TransferPlan

noncomputable section
namespace EFX.Board.Selection
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r m : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v : ι}

open Dense
namespace Released
variable {U : Finset ι} (T : Released P q t h X a U)

theorem full_price (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (f : u ∉ P.G) (b : v ∈ P.G) (n : X v ≠ none) (pos : 0 < height P q t h X a v) :
    (height P q t h X a v : ℝ) + (bcount P q X v : ℝ)*P.rho u ≤
      (⌈h⌉₊:ℝ)-q+ell q h a+q*P.rho u := by
  have low : (⌈h⌉₊:ℝ)-q+ell q h a = (⌈h-((q:ℝ)-a)⌉₊:ℝ) := by unfold ell; ring
  rw [low]
  by_cases e : X v = some false
  · simp [height,b,n,bcount,Jump.b,rate,e]
  have k := height_min b n pos
  rw [rate,if_neg e] at k
  have strict : (height P q t h X a v : ℝ) < ↑⌈h-((q:ℝ)-a)⌉₊ := by
    linarith only [k,Nat.le_ceil (h-((q:ℝ)-a)),E.premium,S.disc]
  have nlt : height P q t h X a v < ⌈h-((q:ℝ)-a)⌉₊ := by exact_mod_cast strict
  have more : (height P q t h X a v : ℝ)+1 ≤ ↑⌈h-((q:ℝ)-a)⌉₊ := by
    exact_mod_cast Nat.succ_le_of_lt nlt
  have count : (bcount P q X v : ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast (b_bounds b n q).2
  linarith only [more,mul_le_mul_of_nonneg_right count (P.rho_pos u).le,rhoF f]

include T

theorem outside (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (high : (q:ℝ)+1 ≤ h+a) (f : u ∉ P.G) (L : ℝ) (safe : h+P.surplus q t h u ≤ L)
    (full : U.card < (positiveG P q t h X a).card →
      (⌈h⌉₊:ℝ)-q+ell q h a+q*P.rho u ≤ L) (b : v ∈ P.G) :
    Safe P u L (transfer P q t h X a U v) := by
  have ok : h+net P q t h X a u ≤ L := by rw [netF _ _ _ _ _ f]; exact safe
  by_cases c : X v = none
  · rw [transfer,if_pos c]
    exact cb_safe le_rfl ((S.title u).trans ok) ((S.one E u).trans ok)
  rw [transfer,if_neg c]
  suffices cap : (dropA P q t h X a U v : ℝ)+(bcount P q X v : ℝ)*P.rho u ≤ L by
    apply ab_safe
    · intro _
      push_cast; linarith only [cap,rhoF f]
    · push_cast; linarith only [cap]
  by_cases pos : 0 < height P q t h X a v
  · have cnt := T.countR v
    by_cases mem : v ∈ U
    · rw [flag,if_pos mem,Nat.cast_one] at cnt
      linarith only [height_min b c pos,S.priceF E f b c,cnt,ok,rhoF f]
    have small : U.card < (positiveG P q t h X a).card := by
      by_contra! large
      have eq := Finset.eq_of_subset_of_card_le T.top.sub large
      exact mem (eq.symm ▸ (show v ∈ positiveG P q t h X a from Finset.mem_filter.mpr ⟨b,pos⟩))
    rw [flag,if_neg mem,Nat.cast_zero] at cnt
    linarith only [cnt,(full_price E S f b c pos).trans (full small)]
  have zero : dropA P q t h X a U v = 0 := by simp [dropA,Nat.eq_zero_of_not_pos pos]
  rw [zero,Nat.cast_zero]
  have count : (bcount P q X v : ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast (b_bounds b c q).2
  linarith only [mul_le_mul_of_nonneg_right count (P.rho_pos u).le,
    high,S.lower u f,rhoF f,safe]

end Released
end EFX.Board.Selection
