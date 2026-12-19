import EFX.BridgeFloor
import EFX.BridgeGate

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

variable {w : ι} {a b T : ℕ}

structure Plan (N : Finset ι) (d : ι) (A z T q : ℕ) (v : ℝ) (x y : ι → ℕ) : Prop where
  amount : ∑ l ∈ N,x l = A
  fill : Fill v N x y z
  high : ∀ l ∈ N, x l ≤ T+1
  low : ∀ l ∈ N, l ≠ d → T ≤ x l
  count : ∀ l ∈ N, 0 < y l → x l ≤ T
  floor : ∀ l ∈ N, (q : ℝ)*v ≤ rate v (x l) (y l)
  pay : ∀ l ∈ N, ∀ k ∈ N, Covers v (rate v (x l) (y l)) (x k) (y k)

theorem Low.apply_plan (U : Low P q t h X i j d r z v)
    (D : Plan (F P X) d (P.s 0) z T q v x y)
    (cross : ∀ l ∉ F P X, ∀ k ∈ F P X,
      Covers (P.rho l) ((q : ℝ)+P.surplus q t h l) (x k) (y k)) :
    Solvable P.v P.s := by
  let N := F P X
  let M := G P X
  let c := fun l => if l ∈ N then x l else 0
  let e := fun l => if l ∈ N then y l else q+1
  have off (l : ι) (lm : l ∈ M) : l ∉ N :=
    fun k => Finset.disjoint_left.mp (separated P (owners X)) k lm
  refine solve (x := c) (y := e) U.quota ?_ ?_ ?_
  · rw [split P,Finset.sum_union (separated _ _),
      Finset.sum_congr (s₁ := F P X) (g := x) rfl (by intro l lm; exact if_pos lm),
      Finset.sum_eq_zero (s := G P X) (by intro l lm; exact if_neg (off _ lm)),D.amount,add_zero]
  · rw [split P,Finset.sum_union (separated _ _),
      Finset.sum_congr (s₁ := F P X) (g := y) rfl (by intro l lm; exact if_pos lm),
      Finset.sum_congr (s₁ := G P X) (g := fun _ => q+1) rfl
        (by intro l lm; exact if_neg (off _ lm)),D.fill.stock,Finset.sum_const,smul_eq_mul,
      Nat.mul_comm,Nat.add_comm,U.stockB]
  intro l k _
  by_cases f : l ∈ N
  · have self : wallet P (owners X) c e l = rate (P.rho l) (x l) (y l) := by
      simp [wallet,c,e,f,(Finset.mem_sdiff.mp f).2]
    rw [self]
    by_cases g : k ∈ N
    · rw [show c k = x k from if_pos g,show e k = y k from if_pos g]
      exact to_true U.quote U.vlt.le f g (U.top _ f) D.low D.high (D.count _ g) (D.pay _ f _ g)
    rw [show c k = 0 from if_neg g,show e k = q+1 from if_neg g]
    apply pureB
    have low := D.floor l f
    unfold rate at low ⊢
    have tr := transfer_left (a := 0) (b := (q : ℝ)) (c := (x l : ℝ)) (d := (y l : ℝ))
      (P.rho_pos l).le (U.top _ f) (Nat.cast_nonneg _) (by simpa using low)
    simpa using tr
  have own : (q : ℝ)+P.surplus q t h l ≤ wallet P (owners X) c e l := by
    unfold wallet
    split
    · rename_i mem; exact (can_pay U.toEvent.book mem).2
    rename_i no
    have g : l ∈ P.G := by
      by_contra! m
      exact f (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr m,no⟩)
    simp only [rate,c,e,if_neg f,Nat.cast_zero,zero_add,Nat.cast_add,Nat.cast_one]
    exact floor_pay U.toEvent.book g no
  by_cases u : k ∈ N
  · rw [show c k = x k from if_pos u,show e k = y k from if_pos u]
    obtain ⟨ga,gb⟩ := cross l f k u
    exact ⟨fun m => (ga m).trans own,fun m => (gb m).trans own⟩
  rw [show c k = 0 from if_neg u,show e k = q+1 from if_neg u]
  refine pureB (le_trans ?_ own)
  linarith only [P.surplusB q t h l,mul_le_mul_of_nonneg_left (P.rho_le l) (Nat.cast_nonneg q)]

namespace Gate
variable (U : Gate P q t h X i j d r z v w a b)
include U

theorem use_plan (D : Plan (F P X) d (P.s 0) z T q v x y)
    (tq : T ≤ q)
    (extra : ∀ k ∈ F P X, 0 < y k → ∃ p : ℝ, p ≤ 1 ∧
      (x k : ℝ)+((y k : ℝ)-1)*p ≤ q ∧ (x k : ℝ)+((y k : ℝ)-1)*p ≤ a+((z : ℝ)-1)*p) :
    Solvable P.v P.s := by
  refine U.toLow.apply_plan D ?_
  intro l lm k km
  rcases Nat.eq_zero_or_pos (y k) with zz|zz
  · rw [zz]
    apply pureA
    linarith only [show (x k : ℝ) ≤ q+1 by exact_mod_cast (D.high _ km).trans (Nat.succ_le_succ tq),
      P.surplus_nn q t h l]
  obtain ⟨p,one,bd,th⟩ := extra k km zz
  exact U.pay lm (D.fill.bound km) zz one bd th

end Gate

end EFX.Board.Bridge
