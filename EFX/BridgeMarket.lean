import EFX.BridgeRounding
import EFX.BridgePlan

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

variable {w : ι} {a b T : ℕ}
def Late (P : Board ι) (q : ℕ) (X : ι → Jump.Pick) (z : ℕ) (v : ℝ) :=
  ((q : ℝ)+1)*v*(F P X).card ≤ (P.s 0 : ℝ)+z*v

theorem Low.plan (U : Low P q t h X i j d r z v) (late : Late P q X z v) :
    ∃ T x y, T < q ∧ Plan (F P X) d (P.s 0) z T q v x y := by
  let s := (F P X).card
  have pos : 0 < (s : ℝ) := by exact_mod_cast U.num
  let L := ((P.s 0 : ℝ)+z*v)/s
  have nz := U.vpos
  have nn : 0 ≤ L := by unfold L; positivity
  let T := ⌊L⌋₊
  have fl : (T : ℝ) ≤ L := Nat.floor_le nn
  have fh : L < (T : ℝ)+1 := Nat.lt_floor_add_one L
  have tot : (P.s 0 : ℝ)+z*v = s*L := by unfold L; rw [mul_div_cancel₀ _ pos.ne']
  have sm : L < q := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [← tot,mul_comm (s : ℝ)]
    exact U.boundA
  have tq : T < q := by exact_mod_cast fl.trans_lt sm
  have room : P.s 0 ≤ (T+1)*s := by
    exact_mod_cast (show (P.s 0 : ℝ) ≤ ((T : ℝ)+1)*s by
      linarith only [tot,mul_nonneg (Nat.cast_nonneg z) nz.le,
        mul_le_mul_of_nonneg_left fh.le pos.le])
  obtain ⟨x,H⟩ := choose_seed U.winnerF
    ((Nat.mul_le_mul_right _ (tq.le.trans (Nat.le_succ q))).trans U.manyA.le) room
  obtain ⟨y,Y⟩ := fill x z ⟨_,U.winnerF⟩ U.vpos
  have val : ((∑ l ∈ F P X,x l) : ℝ)+z*v = (F P X).card*L := by
    rw [← Nat.cast_sum,H.amount]; exact tot
  exact ⟨T,x,y,tq,H.amount,Y,H.high,H.low,fun l a => Y.count val rfl U.vpos a,
    fun l a => Y.promote a U.vpos U.manyA late tot tq fh fl H.amount H.high H.uniform,
    Y.low ⟨_,U.winnerF⟩ U.vpos H.high H.uniform val rfl U.vlt.le⟩

theorem Low.one (U : Low P q t h X i j d r z v) (late : Late P q X z v)
    (one : z = 1) : Solvable P.v P.s := by
  obtain ⟨T,x,y,tq,D⟩ := U.plan late
  refine U.apply_plan D ?_
  intro l _ k km
  have c := D.high _ km
  have e := D.fill.bound km
  exact by_size (q := q) (by omega) (le_add_of_nonneg_right (P.surplus_nn _ _ _ _))
    (by linarith only [P.surplusB q t h l,
      mul_le_mul_of_nonneg_left (P.rho_le l) (Nat.cast_nonneg q)]) (P.rho_pos l).le

namespace Gate
variable (U : Gate P q t h X i j d r z v w a b)
include U

theorem slope (many : 2 ≤ z) :
    ∃ p : ℝ, v ≤ p ∧ p ≤ 1 ∧ ((z : ℝ)-1)*p = b := by
  have k : 0 < (z : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < z from many))
  refine ⟨(b : ℝ)/(z-1),?_,?_,mul_div_cancel₀ _ k.ne'⟩
  · rw [le_div_iff₀ k,mul_comm]; exact U.bmin
  rw [div_le_iff₀ k,one_mul,le_sub_iff_add_le]
  exact_mod_cast U.bsmall

theorem high (late : Late P q X z v) (above : q < a+b) : Solvable P.v P.s := by
  obtain ⟨T,x,y,tq,D⟩ := U.toLow.plan late
  refine U.use_plan D tq.le ?_
  intro k km pos
  have val : ((∑ l ∈ F P X,x l) : ℝ)+z*v ≤ (F P X).card*(q : ℝ) := by
    rw [← Nat.cast_sum,D.amount,mul_comm ((F P X).card : ℝ)]; exact U.boundA.le
  have c := D.fill.min_le km pos val
  unfold rate at c
  have large : (q : ℝ)+1 ≤ a+(b : ℝ) := by exact_mod_cast above
  exact ⟨v,U.toLow.vlt.le,by linarith only [c],by linarith only [c,U.bmax,large]⟩

theorem far (late : Late P q X z v) (many : 2 ≤ z) (cap : a+b ≤ q)
    (small : P.s 0 + (F P X).card + b ≤ (a+b)*(F P X).card) :
    Solvable P.v P.s := by
  obtain ⟨T,x,y,tq,D⟩ := U.toLow.plan late
  obtain ⟨p,low,hi,eq⟩ := U.slope many
  refine U.use_plan D tq.le ?_
  intro k km pos
  have h := D.fill.tight km pos
  rw [← Nat.cast_sum,D.amount] at h
  have c : rate v (x k) (y k) - v ≤ (a : ℝ)+b-1 := by
    have bd : (P.s 0 : ℝ) + (F P X).card + b ≤ ((a : ℝ)+b)*(F P X).card := by
      exact_mod_cast small
    apply le_of_mul_le_mul_left _ (show 0 < ((F P X).card : ℝ) by exact_mod_cast U.toLow.num)
    linarith only [bd,U.bmin,h]
  have inc := mul_le_mul_of_nonneg_right
    (show (y k : ℝ) ≤ z by exact_mod_cast D.fill.bound km) (sub_nonneg.mpr low)
  unfold rate at c
  have ok : (x k : ℝ)+((y k : ℝ)-1)*p ≤ (a : ℝ)+b := by
    linarith only [c,eq,inc,U.bmax]
  exact ⟨p,hi,ok.trans (by exact_mod_cast cap),by rwa [eq]⟩

end Gate

end EFX.Board.Bridge
