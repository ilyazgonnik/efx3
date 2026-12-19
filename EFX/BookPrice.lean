import EFX.Book
import EFX.SeedCost
import EFX.LexFill

noncomputable section
namespace EFX.Board
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

def surplus (P : Board ι) (q : ℕ) (t h : ℝ) (l : ι) :=
  max (P.K l - h) (max ((q : ℝ)*(P.R l-1)) (((q : ℝ)+1)*P.R l - (q+t)))

def tag (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) :=
  price (owners X) (uppers X) q t h
def cargo (P : Board ι) (q : ℕ) (X : ι → Jump.Pick) :=
  lot P.G (owners X) (uppers X) 0 1 2 q

section
omit [DecidableEq ι]
theorem surplusC (P : Board ι) (q : ℕ) (t h : ℝ) (l : ι) :
    P.K l - h ≤ P.surplus q t h l := le_max_left _ _
theorem surplusB (P : Board ι) (q : ℕ) (t h : ℝ) (l : ι) :
    (q : ℝ)*(P.R l-1) ≤ P.surplus q t h l :=
  le_trans (le_max_left _ _) (le_max_right _ _)
theorem surplusU (P : Board ι) (q : ℕ) (t h : ℝ) (l : ι) :
    ((q : ℝ)+1)*P.R l - (q+t) ≤ P.surplus q t h l :=
  le_trans (le_max_right _ _) (le_max_right _ _)
theorem surplus_nn (P : Board ι) (q : ℕ) (t h : ℝ) (l : ι) :
    0 ≤ P.surplus q t h l :=
  (mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr (P.one_R l))).trans (P.surplusB q t h l)

theorem title_eq (ok : P.allowed q t h i none) :
    P.surplus q t h i = P.K i - h := by
  change h ≤ P.score q t i at ok
  obtain ⟨a,b⟩ := le_min_iff.mp ok
  unfold baseScore at a b
  exact max_eq_left (max_le (by linarith) (by linarith))

theorem lower_eq (ok : P.allowed q t h i (some false)) :
    P.surplus q t h i = (q : ℝ)*(P.R i-1) := by
  rw [allowed,P.base_active i (show P.R i ≤ t from ok.2)] at ok
  obtain ⟨a,b⟩ := ok
  unfold baseScore at a
  unfold surplus
  rw [max_eq_left (show ((q : ℝ)+1)*P.R i - (q+t) ≤ (q : ℝ)*(P.R i-1) by linarith)]
  exact max_eq_right (by linarith)

theorem upper_eq (ok : P.allowed q t h i (some true)) :
    P.surplus q t h i = ((q : ℝ)+1)*P.R i - (q+t) := by
  obtain ⟨a,b,_⟩ := ok
  rw [P.upper_active i b] at a
  unfold baseScore at a
  unfold surplus
  rw [max_eq_right (show (q : ℝ)*(P.R i-1) ≤ ((q : ℝ)+1)*P.R i - (q+t) by linarith)]
  exact max_eq_right (by linarith)
end

namespace Book
variable (H : P.Book q t h X r)
include H

theorem base_le : (q : ℝ) ≤ h := le_trans (by exact_mod_cast H.layer) H.floor
theorem one : (1 : ℝ) ≤ q := by exact_mod_cast H.depth
theorem protect (l : ι) : P.R l - 1 ≤ P.surplus q t h l :=
  (le_mul_of_one_le_left (sub_nonneg.mpr (P.one_R l)) H.one).trans (P.surplusB q t h l)
theorem rightC (l : ι) : P.raised l 2 ≤
    (h + P.surplus q t h l) * P.v l 0 := by
  rw [P.c_val]
  refine max_le (le_mul_of_one_le_left (P.pos l 0).le ?_) ?_
  · exact le_add_of_le_of_nonneg (P.unit.trans H.floor) (P.surplus_nn q t h l)
  · rw [← P.Kc l]
    exact mul_le_mul_of_nonneg_right (by linarith only [P.surplusC q t h l]) (P.pos l 0).le

theorem own_price (l : ι) : value (P.raised l) (P.cargo q X l) =
    (tag q t h X l + P.surplus q t h l) * P.v l 0 := by
  have ok := H.choice l
  rcases e : X l with _ | b
  · rw [e] at ok
    have win := H.hit.wins l (by simp [e])
    simp [cargo,lot,tag,Sweep.price,e,P.c_val,max_eq_right win,title_eq ok,add_comm h,P.Kc]
  · cases b
    · rw [e] at ok
      by_cases g : l ∈ P.G
      · simp [cargo,lot,tag,Sweep.price,flag,e,g,value_parcel,P.b_val,lower_eq ok]
        rw [← P.Rc l]; ring
      · simp [cargo,lot,tag,Sweep.price,e,g,value_parcel,P.a_val,lower_eq ok,P.outside g]
    · rw [e] at ok
      have g : l ∈ P.G := ok.2.2
      simp [cargo,lot,tag,Sweep.price,flag,e,g,value_parcel,P.b_val,upper_eq ok]
      rw [← P.Rc l]; ring

theorem bound_price (l k : ι) :
    value (P.raised l) (P.cargo q X k) ≤
      (tag q t h X k + P.surplus q t h l) * P.v l 0 := by
  have a : Prices P.raised (P.cargo q X) 0 (tag q t h X) := H.hit.prices
  have z := a l k 0 (Or.inl rfl)
  rw [P.a_val,H.own_price] at z
  linarith only [z]

theorem ordinaryF (f : i ∈ P.Gᶜ \ owners X) :
    P.cargo q X i = parcel q 0 ∧ tag q t h X i = q := by
  obtain ⟨ng,nc⟩ := Finset.mem_sdiff.mp f
  have g := Finset.mem_compl.mp ng
  have u : i ∉ uppers X := fun a => g (Finset.mem_sdiff.mp (H.hit.extra a)).1
  simp [cargo,lot,tag,Sweep.price,g,nc,u]

end Book
end EFX.Board
