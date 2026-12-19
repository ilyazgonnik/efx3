import EFX.SelectionData

/-! Choice of a designated F position and the amount placed on it before
any further B append. The all-B choice also handles a weak endpoint. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j u x : ι}
variable {W V : Finset ι}

namespace CrossF

variable {z n k l y s : ℕ} {d : ι} {Y : Allocation ι} {Z : Finset ι}

structure Plan (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (n z y : ℕ) : Prop where
  depth : n = P.bidD q t h z
  room : n ≤ ⌈h⌉₊
  fit : y ≤ z
  floor : target h n ≤ P.bidH q t h y
  prev : 0 < y → P.bidH q t h (y-1) ≤ n
  full : y < z → (n:ℝ) ≤ P.bidH q t h y
  cap : ∀ u ∈ P.G, (z:ℝ)*P.rho u - net P q t h X a u ≤ target h (n+1)

theorem choose_plan (M : Mode P q t h X i j r a) (zp : 0 < z) (zr : z < r)
    (adj : z+1 < r ∨ P.bidD q t h (z-1) < P.bidD q t h z) :
    ∃ y, Plan P q t h X a (P.bidD q t h z) z y := by
  have E := M.toEvent
  let n := P.bidD q t h z
  have room : n ≤ ⌈h⌉₊ := (E.bidD_le z).trans (zr.le.trans (E.bound.trans (ceilQ E)))
  have cap (u) (g : u ∈ P.G) : (z:ℝ)*P.rho u - net P q t h X a u ≤ target h (n+1) := by
    rcases adj with le|jump
    · have ctr := M.first (z+1) le.le (Or.inl le)
      exact (ctr.strong E (Nat.lt_succ_self z) g).trans (E.bidD_upper z).le
    have bound := M.first z zr.le (Or.inl zr)
    have small : P.bidH q t h (z-1) < target h n :=
      lt_of_not_ge (fun e => jump.not_ge (E.bidD_ge.mpr e))
    have test := bound.weak E zp le_rfl g
    rw [target,Nat.cast_add,Nat.cast_one]
    unfold target at small
    linarith only [small,test]
  by_cases prev : P.bidH q t h (z-1) ≤ (n:ℝ)
  · exact ⟨z,rfl,room,le_rfl,E.bidD_lower z,fun _ => prev,fun e => (lt_irrefl _ e).elim,cap⟩
  have ask : ∃ y : ℕ, (n:ℝ) ≤ P.bidH q t h y := ⟨z-1,(lt_of_not_ge prev).le⟩
  let y := Nat.find ask
  have ge : (n:ℝ) ≤ P.bidH q t h y := Nat.find_spec ask
  have ym : y ≤ z-1 := Nat.find_min' ask (lt_of_not_ge prev).le
  refine ⟨y,rfl,room,by omega,?_,?_,fun _ => ge,cap⟩
  · rw [target]; linarith only [ge,Nat.le_ceil h]
  · intro yp
    exact le_of_not_gt (fun e => (Nat.not_le_of_lt (show y-1 < y by omega))
      (Nat.find_min' ask e.le))

namespace Plan

variable (T : Plan P q t h X a n z y)
variable (E : P.Event q t h X i j r)
include T

theorem billG (g : u ∈ P.G) :
    ((⌈h⌉₊-n : ℕ):ℝ) + z * P.rho u ≤ (h + net P q t h X a u) + 1 := by
  have c := T.cap u g
  rw [target,Nat.cast_add,Nat.cast_one] at c
  rw [Nat.cast_sub T.room]
  linarith only [c]

include E

theorem billC (f : u ∉ P.G) :
    ((⌈h⌉₊-n : ℕ):ℝ) + z * P.rho u ≤ (h + net P q t h X a u) + 1 := by
  have c := E.bidD_upper z
  rw [← T.depth,target,Nat.cast_add,Nat.cast_one] at c
  rw [Nat.cast_sub T.room,netF _ _ _ _ _ f]
  linarith only [c,E.bidH_ge z f]

theorem pureG (H : Support P q t h X a) (g : u ∈ P.G) :
    (⌈h⌉₊:ℝ) + (↑(z-y : ℕ))*P.rho u ≤ (h + net P q t h X a u) + 1 := by
  rcases T.fit.eq_or_lt with e|l
  · rw [e,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
    linarith only [H.nn u,ceilGap E]
  rw [Nat.cast_sub T.fit]
  have hy := (T.full l).trans (E.bidH_le y)
  have b := T.cap u g
  rw [target,Nat.cast_add,Nat.cast_one] at b
  linarith only [hy,b,mul_le_mul_of_nonneg_left (rhoG g) (Nat.cast_nonneg y (α := ℝ))]

theorem pureC (f : u ∉ P.G) :
    (⌈h⌉₊:ℝ) + (↑(z-y : ℕ))*P.rho u ≤ (h + net P q t h X a u) + 1 := by
  rw [netF _ _ _ _ _ f]
  rcases T.fit.eq_or_lt with e|l
  · rw [e,Nat.sub_self,Nat.cast_zero,zero_mul]
    linarith only [ceilGap E,P.surplus_nn q t h u]
  have g := E.bidH_superadd (z-y) y
  rw [Nat.sub_add_cancel T.fit] at g
  have c := E.bidD_upper z
  rw [← T.depth,target,Nat.cast_add,Nat.cast_one] at c
  linarith only [g,c,E.bidH_ge (z-y) f,T.full l]

end Plan
end CrossF
end EFX.Board.Selection
