import EFX.Discount
import EFX.ReserveHigh

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

instance (P : Board ι) (X : ι → Jump.Pick) (b : ι) : Decidable (P.lowerRole X b) := by
  unfold lowerRole; infer_instance

def credit (P : Board ι) (X : ι → Jump.Pick) (a : ℝ) (b : ι) :=
  if P.lowerRole X b then a else 0
def funded (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (b : ι) :=
  P.surplus q t h b + P.credit X a b

namespace Discount
variable (H : P.Discount q t h X i j r m a)
include H

theorem credit_nn (b : ι) : 0 ≤ P.credit X a b := by
  unfold credit
  split
  · exact H.nonneg
  exact le_rfl

theorem paid (b : ι) : P.surplus q t h b ≤ P.funded q t h X a b :=
  le_add_of_nonneg_right (H.credit_nn b)

theorem mixed (b : ι) : ((r : ℝ)-1)*P.rho b + P.R b ≤ m-a + P.funded q t h X a b := by
  by_cases low : P.lowerRole X b
  · have z := H.peak.best b
    rw [mixedBid] at z
    rw [funded,credit,if_pos low]
    linarith only [z]
  have z := H.limit b low
  rw [mixedBid] at z
  rw [funded,credit,if_neg low]
  linarith only [z]

theorem lower (b : ι) : ((q : ℝ)-1)*P.rho b + P.R b ≤ q-a + P.funded q t h X a b := by
  by_cases g : b ∈ P.G
  · rw [← P.rho_in g,funded]
    by_cases low : X b = some false
    · rw [credit,if_pos (show P.lowerRole X b from ⟨g,low⟩),P.rho_in g]
      linarith only [P.surplusB q t h b]
    have z := H.slack b g low
    rw [margin] at z
    linarith only [z,H.credit_nn b]
  have le : P.rho b ≤ 1 := (P.rho_le b).trans_eq (P.outside g)
  have nonneg := sub_nonneg.mpr (show (r : ℝ) ≤ q by exact_mod_cast H.bound)
  linarith only [H.mixed b,H.mass,mul_le_of_le_one_right nonneg le]

end Discount

namespace GSwitch
variable (H : P.GSwitch q t h X i j r m a w l)
include H

theorem side : l ∈ P.G := by
  rcases H.route with ⟨e,_⟩|⟨f,_⟩
  · rw [e]; exact H.group
  exact f.1

theorem mixed_owner : (r : ℝ)*P.rho l = m-a + P.funded q t h X a l := by
  rcases H.route with ⟨e,b⟩|⟨f,b,_⟩
  · have n : ¬ P.lowerRole X l := by rw [e]; exact fun s => H.out s.2
    rw [funded,credit,if_neg n]
    rw [bid_in H.side] at b
    linarith only [b]
  rw [funded,credit,if_pos f]
  rw [bid_in H.side] at b
  linarith only [b]

theorem lower_new (ne : w ≠ l) : P.lowerRole X l ∧
    (q : ℝ)*P.rho w = q-a + P.funded q t h X a w := by
  rcases H.route with ⟨e,_⟩|⟨f,_,pay⟩
  · exact (ne e.symm).elim
  rw [margin] at pay
  have n : ¬ P.lowerRole X w := fun e => H.out e.2
  rw [funded,credit,if_neg n]
  exact ⟨f,by linarith only [pay]⟩

theorem protection : ((q : ℝ)-r)*P.rho l ≤ q-m := by
  have slack : a ≤ P.margin q t h l + P.credit X a l := by
    by_cases lo : P.lowerRole X l
    · rw [credit,if_pos lo]; exact le_add_of_nonneg_left (P.margin_nn _ _ _ _)
    exact (H.slack l H.side (fun x => lo ⟨H.side,x⟩)).trans
      (le_add_of_nonneg_right (H.credit_nn l))
  have win := H.mixed_owner
  rw [margin] at slack
  rw [funded] at win
  linarith only [slack,win]

end GSwitch
end EFX.Board
