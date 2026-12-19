import EFX.JumpMenu

noncomputable section
namespace EFX.Board
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {h p y : ℝ} {U S V D : Finset ι}

def offset (P : Board ι) (h : ℝ) (i : ι) := P.capped i - (h-P.d)
def posted (d : ℕ) (h : ℝ) (U S : Finset ι) (p y : ℝ) (j : ι) :=
  charge U S p y j + if j ∈ S then h-d else 0

theorem Menu.adjust (H : P.Menu P.d h U S p y) :
    Priced Finset.univ P.R (P.offset h) U S p y := by
  apply H.priced.adjust
  · intro i
    exact sub_le_sub (sub_le_sub (le_max_right 1 (P.K i)) le_rfl) le_rfl
  intro i
  unfold offset capped shift
  rcases le_total 1 (P.K i) with a|a
  · rw [max_eq_right a]; exact le_max_right _ _
  · rw [max_eq_left a]
    exact le_trans (by linarith only [P.depth_bound i,H.delta] :
      1 - P.d * P.R i - (h-P.d) ≤ 0) (le_max_left _ _)

theorem Menu.pays (H : P.Menu P.d h U S p y) {i : ι} (hi : i ∈ S) :
    (P.d : ℝ)*P.R i ≤ P.K i := by
  have a := H.priced.accept.take i hi
  have n : 0 ≤ Quota.cost U y i := by unfold Quota.cost; split; exact H.priced.sign; exact le_rfl
  unfold shift at a
  linarith only [a,n,H.delta]

theorem Menu.strong (H : P.Menu P.d h U S p y) {i : ι} (hi : i ∈ S) :
    P.v i 0 ≤ P.v i 2 := by
  have k := (P.depth_bound i).trans (H.pays hi)
  simpa [K,le_div_iff₀ (P.pos i 0)] using k

theorem Menu.estimate (_H : P.Menu P.d h U S p y) (i j : ι) :
    let target := ((P.d : ℝ) * P.R i + net P.R (P.offset h) U S p y i j +
        posted P.d h U S p y j) * P.v i 0
    value (P.raised i) (P.seed U S j) ≤ target ∧
    (i = j → value (P.raised i) (P.seed U S j) = target) := by
  have e : ((P.d : ℝ)*P.R i + net P.R (P.offset h) U S p y i j + posted P.d h U S p y j) * P.v i 0 =
      (if j ∈ S then P.raised i 2 else (P.d : ℝ)*big P.v 0 1 i) +
      (flag U j : ℝ)*big P.v 0 1 i := by
    have c := P.cap_value i
    have r := P.Rc i
    by_cases u : j ∈ U <;> by_cases s : j ∈ S <;>
      simp only [net,posted,offset,flag,u,s,if_true,if_false,Nat.cast_zero,Nat.cast_one]
    all_goals linarith only [c,r,congrArg ((P.d : ℝ) * ·) r]
  dsimp only
  rw [e,seed,value_add,value_parcel,P.b_val]
  by_cases s : j ∈ S
  · simp [s,value_single]
  simp only [if_neg s,value_parcel]
  by_cases g : j ∈ P.G
  · simp [g,P.b_val]
  rw [if_neg g,P.a_val]
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)) le_rfl
  · intro h
    subst j
    rw [big,max_eq_left (P.other i g)]

theorem Menu.prices (H : P.Menu P.d h U S p y) :
    Prices P.raised (P.seed U S) 0 (posted P.d h U S p y) := by
  apply prices_of_support _ _ P.minimum
  intro i j
  rw [P.a_val]
  have own := (H.estimate i i).2 rfl
  have upper := (H.estimate i j).1
  have net_bound : net P.R (P.offset h) U S p y i j ≤ net P.R (P.offset h) U S p y i i := by
    rw [H.adjust.own (Finset.mem_univ i)]
    exact net_le _ _ _ _ _ _ _ _
  apply le_trans upper
  rw [own,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [net_bound]) (P.pos i 0).le

theorem Menu.cover (H : P.Menu P.d h U S p y) (i : ι) :
    P.raised i 2 + (charge U S p y i) * P.v i 0 ≤
      value (P.raised i) (P.seed U S i) + (h-P.d) * P.v i 0 := by
  have own := (H.estimate i i).2 rfl
  rw [H.adjust.own (Finset.mem_univ i)] at own
  have d : P.offset h i ≤ rent P.R (P.offset h) p y i :=
    (le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))
  have g := mul_le_mul_of_nonneg_right d (P.pos i 0).le
  rw [offset,sub_mul,P.cap_value] at g
  have nn : charge U S p y i ≤ posted P.d h U S p y i := by
    unfold posted
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr H.delta
    exact le_rfl
  rw [own]
  linarith only [g,mul_le_mul_of_nonneg_right nn (P.pos i 0).le,
    congrArg ((P.d : ℝ) * ·) (P.Rc i)]

end EFX.Board
