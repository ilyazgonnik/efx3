import EFX.BidFirstSafe

/-! Adding a whole number of preferred A/B layers to a physical certificate. -/
noncomputable section
namespace EFX.Board.BidFirst
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j : ι}

def preferred (P : Board ι) (u : ι) : Good := if u ∈ P.G then 1 else 0

def bonus (P : Board ι) (l : ℕ) (u : ι) := parcel l (preferred P u)

theorem pref (P : Board ι) (u : ι) : P.v u (preferred P u) = big P.v 0 1 u := by
  by_cases g : u ∈ P.G
  · rw [preferred,if_pos g,big,max_eq_right (P.group u g)]
  rw [preferred,if_neg g,big,max_eq_left (P.other u g)]

theorem pref_le (P : Board ι) (u v : ι) :
    P.v u (preferred P v) ≤ big P.v 0 1 u := by
  unfold preferred
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem bonusStock (P : Board ι) (l : ℕ) :
    supply (bonus P l) = triple 0 1 2 (l*P.Gᶜ.card) (l*P.G.card) 0 := by
  have fa (u : ι) : bonus P l u 0 = l * flag P.Gᶜ u := by
    by_cases g : u ∈ P.G <;> simp [bonus,preferred,g,parcel,flag]
  have fb (u : ι) : bonus P l u 1 = l * flag P.G u := by
    by_cases g : u ∈ P.G <;> simp [bonus,preferred,g,parcel,flag]
  have fc (u : ι) : bonus P l u 2 = 0 := by
    by_cases g : u ∈ P.G <;> simp [bonus,preferred,g,parcel]
  funext p
  rcases labels.cover p with rfl|rfl|rfl
  · simp only [supply,fa,← Finset.mul_sum,sum_flag,labels.fst]
  · simp only [supply,fb,← Finset.mul_sum,sum_flag,labels.snd]
  · simp [supply,fc,labels.thd]

theorem restore {Y : Allocation ι} (protect : ∀ u v, Safe P u (bill P u (Y u)) (Y v))
    (l : ℕ) : Fair P.v (Y + bonus P l) := by
  apply (fair_iff _ _).mpr
  intro u v p hp
  rw [Pi.add_apply,Pi.add_apply,value_add,value_add,bonus,bonus,value_parcel,value_parcel,pref]
  have main := (protect u v).1
  have b := P.pos u 0
  by_cases old : 0 < Y v p
  · have e := mul_le_mul_of_nonneg_right ((protect u v).2 p old) b.le
    rw [bill_scale,add_mul,bill_scale,row_scale] at e
    linarith only [e,mul_le_mul_of_nonneg_left (pref_le P u v) (Nat.cast_nonneg l (α := ℝ))]
  have e := mul_le_mul_of_nonneg_right main b.le
  rw [bill_scale,add_mul,bill_scale,P.Rc] at e
  have ne : preferred P v = p := by
    by_contra ne
    simp [bonus,parcel,ne,Nat.eq_zero_of_not_pos old] at hp
  have pos : 0 < l := by
    simpa [bonus,parcel,ne,Nat.eq_zero_of_not_pos old] using hp
  have t := mul_le_mul_of_nonneg_left (pref_le P u v)
    (sub_nonneg.mpr (show (1 : ℝ) ≤ l by exact_mod_cast pos))
  rw [← ne]
  linarith only [e,t]

theorem close {Y : Allocation ι} {l : ℕ}
    (stockA : supply Y 0 + l*P.Gᶜ.card = P.s 0)
    (stockB : supply Y 1 + l*P.G.card = P.s 1)
    (stockC : supply Y 2 = P.s 2)
    (protect : ∀ u v, Safe P u (bill P u (Y u)) (Y v)) :
    Solvable P.v P.s := by
  refine ⟨Y + bonus P l,?_,restore protect l⟩
  unfold Complete
  rw [supply_add,bonusStock]
  funext p
  rcases labels.cover p with rfl|rfl|rfl
  · rw [Pi.add_apply,labels.fst,stockA]
  · rw [Pi.add_apply,labels.snd,stockB]
  · rw [Pi.add_apply,labels.thd,add_zero,stockC]

end EFX.Board.BidFirst
