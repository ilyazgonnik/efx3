import EFX.BridgeMarket
import EFX.BridgeBoundary
import EFX.BridgeBalance

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

namespace Gate
variable {w : ι} {a b : ℕ} (U : Gate P q t h X i j d r z v w a b)
include U

theorem near (late : Late P q X z v) (many : 2 ≤ z) (cap : a+b ≤ q)
    (big : (a+b)*(F P X).card < P.s 0 + (F P X).card + b)
    (below : P.s 0 + b < (a+b)*(F P X).card) : Solvable P.v P.s := by
  let N := F P X
  let T := a+b-1
  have nz : 0 < (z : ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < z from many))
  have bp : 0 < b := by exact_mod_cast (mul_pos nz U.toLow.vpos).trans_le U.bmin
  have eq : a+b = T+1 := by unfold T; omega
  have tq : T < q := by omega
  have at' : a ≤ T := by omega
  have dm := U.winnerF
  have nn : 0 < N.card := U.toLow.num
  change (a+b)*N.card < P.s 0+N.card+b at big
  change P.s 0+b < (a+b)*N.card at below
  have num : 2 ≤ N.card := by omega
  have dec : (T+1)*N.card = (T+1)*(N.card-1)+(T+1) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel nn]
  have rest : (N.erase d).card = N.card-1 := Finset.card_erase_of_mem dm
  have non : (N.erase d).Nonempty := Finset.card_pos.mp (by omega)
  rw [eq] at below big
  have low : T*(N.erase d).card ≤ P.s 0-a := by
    rw [rest]
    rw [dec,Nat.succ_mul] at big
    omega
  have high : P.s 0-a ≤ (T+1)*(N.erase d).card := by
    rw [rest]; omega
  have rem : a ≤ P.s 0 := by
    rw [dec,Nat.succ_mul] at big
    omega
  obtain ⟨u,sum,range,_⟩ := balance non low high
  let x := fun l => if l = d then a else u l
  have xd : x d = a := if_pos rfl
  have xa : ∑ l ∈ N,x l = P.s 0 := by
    have out (l : ι) (m : l ∈ N.erase d) : x l = u l := if_neg (Finset.mem_erase.mp m).1
    rw [← Finset.sum_erase_add _ _ dm,Finset.sum_congr rfl out,xd,sum,Nat.sub_add_cancel rem]
  have lows (l : ι) (m : l ∈ N) (ne : l ≠ d) : T ≤ x l := by
    rw [show x l = u l from if_neg ne]
    exact (range l (Finset.mem_erase.mpr ⟨ne,m⟩)).1
  have tops (l : ι) (m : l ∈ N) : x l ≤ T+1 := by
    by_cases e : l = d
    · rw [e,xd]; omega
    rw [show x l = u l from if_neg e]
    exact (range l (Finset.mem_erase.mpr ⟨e,m⟩)).2
  obtain ⟨y,Y⟩ := fill x z (show N.Nonempty from ⟨_,dm⟩) U.toLow.vpos
  have good (l : ι) (lm : l ∈ N) : (T : ℝ) ≤ rate v (x l) (y l) ∧
      (q : ℝ)*v ≤ rate v (x l) (y l) :=
    Y.dominates dm xd xa lows tops U.toLow.vpos U.toLow.vlt U.toLow.manyA
      late below eq U.left (U.gain many) U.bmin U.bmax lm
  have count (l : ι) (m : l ∈ N) (pos : 0 < y l) : x l ≤ T := by
    have bd : (P.s 0 : ℝ) + b + 1 ≤ ((T : ℝ)+1)*N.card := by exact_mod_cast below
    have yx := Y.tight m pos
    rw [← Nat.cast_sum,xa] at yx
    have fl : (x l : ℝ) < T+1 := by
      have price : (x l : ℝ) ≤ rate v (x l) (y l)-v := by
        unfold rate
        linarith only [le_mul_of_one_le_left U.toLow.vpos.le
          (show (1 : ℝ) ≤ y l by exact_mod_cast pos)]
      apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg N.card)
      linarith only [yx,bd,U.bmin,mul_le_mul_of_nonneg_left price (Nat.cast_nonneg N.card)]
    exact Nat.le_of_lt_succ (by exact_mod_cast fl)
  have D : Plan N d (P.s 0) z T q v x y := by
    refine ⟨xa,Y,tops,lows,count,fun _ m => (good _ m).2,?_⟩
    intro l lm k km
    refine by_price U.toLow.vlt.le ?_ (Y.minimum _ lm _ km)
    linarith only [(good _ lm).1,show (x k : ℝ) ≤ T+1 by exact_mod_cast tops _ km]
  obtain ⟨p,vp,one,eqp⟩ := U.slope many
  refine U.use_plan D tq.le ?_
  intro k km pos
  have limit : (a : ℝ)+(b : ℝ) ≤ q := by exact_mod_cast cap
  have safe : (x k : ℝ)+((y k : ℝ)-1)*p ≤ a+((z : ℝ)-1)*p := by
    have pp := U.toLow.vpos.le.trans vp
    by_cases kd : k = d
    · subst k
      rw [xd]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (show (y d : ℝ) ≤ z by exact_mod_cast Y.bound dm) 1) pp)
    have more := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨kd,km⟩ : k ∈ N.erase d)
    have stock := Y.stock
    rw [← Finset.sum_erase_add _ _ dm] at stock
    have qty : (y k : ℝ)+y d ≤ z := by exact_mod_cast (show y k+y d ≤ z from (Nat.add_le_add_right more _).trans stock.le)
    have z0 := (good _ dm).1
    rw [rate,xd] at z0
    linarith only [mul_le_mul_of_nonneg_right qty pp,
      mul_le_mul_of_nonneg_left vp (Nat.cast_nonneg (y d)),z0,
      show (x k : ℝ) ≤ T by exact_mod_cast count _ km pos]
  exact ⟨p,one,safe.trans (by rwa [eqp]),safe⟩

end Gate

end EFX.Board.Bridge
