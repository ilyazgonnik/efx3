import EFX.BidFirstQueue

/-! A G bundle already containing B can use the F-vs-G comparison
created by restoring l favourite layers. This comparison follows a fixed
G position while all permutations stay inside F. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

def Covered (P : Board ι) (l : ℕ) (u v : ι) (L : ℝ) (x : Bundle) :=
  Safe P u L x ∨
    (v ∈ P.G ∧ 0 < x 1 ∧ Safe P u (L + (l : ℝ)*(P.R u - P.rho u)) x)

omit [DecidableEq ι] in
theorem Covered.mono {L L' : ℝ} {x : Bundle} (s : Covered P l u v L x) (le : L ≤ L') :
    Covered P l u v L' x :=
  s.imp (fun a => a.mono le)
    (fun ⟨g,b,e⟩ => ⟨g,b,e.mono (add_le_add_right le _)⟩)

theorem restore {Y : Allocation ι} (l : ℕ) (protect : ∀ u v, Covered P l u v (bill P u (Y u)) (Y v))
    : Fair P.v (Y + bonus P l) := by
  apply (fair_iff _ _).mpr
  intro u v p hp
  rw [Pi.add_apply,Pi.add_apply,value_add,value_add,bonus,bonus,value_parcel,value_parcel,pref]
  have b := P.pos u 0
  rcases protect u v with ok|⟨g,bpos,shift⟩
  swap
  · have old : 0 < Y v p := by
      by_contra nv
      by_cases pv : preferred P v = p
      · rw [← pv,preferred,if_pos g] at nv; exact nv bpos
      simp [bonus,parcel,pv,Nat.eq_zero_of_not_pos nv] at hp
    have e := mul_le_mul_of_nonneg_right (shift.2 p old) b.le
    rw [bill_scale,add_mul,add_mul,bill_scale,row_scale,mul_assoc _ (_ - _),sub_mul,
      P.Rc,P.rho_mul] at e
    rw [preferred,if_pos g]
    linarith only [e]
  have main := ok.1
  by_cases old : 0 < Y v p
  · have e := mul_le_mul_of_nonneg_right (ok.2 p old) b.le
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
    (protect : ∀ u v, Covered P l u v (bill P u (Y u)) (Y v)) :
    Solvable P.v P.s := by
  refine ⟨Y + bonus P l,?_,restore l protect⟩
  unfold Complete
  rw [supply_add,bonusStock]
  funext p
  rcases labels.cover p with rfl|rfl|rfl
  · rw [Pi.add_apply,labels.fst,stockA]
  · rw [Pi.add_apply,labels.snd,stockB]
  · rw [Pi.add_apply,labels.thd,add_zero,stockC]

end EFX.Board.BidFirst.Shifted
