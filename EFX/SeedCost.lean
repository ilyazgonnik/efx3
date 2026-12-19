import EFX.CutRoles

noncomputable section
namespace EFX.Board
open Dense Quota

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)

def raised := Sweep.w P.v 0 1 2
def capped (i : ι) := max 1 (P.K i) - P.d * P.R i

def seed (U S : Finset ι) (i : ι) : Bundle :=
  (if i ∈ S then single 2 else parcel P.d (if i ∈ P.G then 1 else 0)) +
    parcel (flag U i) 1

omit [DecidableEq ι] in
theorem a_val (i : ι) : P.raised i 0 = P.v i 0 := by simp [raised,Sweep.w]
omit [DecidableEq ι] in
theorem b_val (i : ι) : P.raised i 1 = big P.v 0 1 i := by simp [raised,Sweep.w]
omit [DecidableEq ι] in
theorem c_val (i : ι) : P.raised i 2 = max (P.v i 0) (P.v i 2) := by simp [raised,Sweep.w]

omit [DecidableEq ι] in
theorem minimum (i : ι) (x : Good) : P.raised i 0 ≤ P.raised i x := by
  have cover : ∀ z : Good, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases cover x with rfl | rfl | rfl
  · exact le_rfl
  · rw [P.a_val,P.b_val]; exact le_max_left _ _
  · rw [P.a_val,P.c_val]; exact le_max_left _ _

omit [DecidableEq ι] in
theorem raised_nonneg : Nonnegative P.raised :=
  fun i x => (show 0 ≤ P.raised i 0 from by rw [P.a_val]; exact (P.pos i 0).le).trans (P.minimum i x)

omit [DecidableEq ι] in
theorem depth_bound (i : ι) : 1 ≤ (P.d : ℝ)*P.R i :=
  one_le_mul_of_one_le_of_one_le P.unit (P.one_R i)

omit [DecidableEq ι] in
theorem cap_value (i : ι) :
    P.capped i * P.v i 0 = P.raised i 2 - (P.d : ℝ) * big P.v 0 1 i := by
  have e : max 1 (P.K i) * P.v i 0 = max (P.v i 0) (P.v i 2) := by
    rcases le_total (P.K i) 1 with h|h
    · have r := mul_le_mul_of_nonneg_right h (P.pos i 0).le
      rw [P.Kc,one_mul] at r
      rw [max_eq_left h,one_mul,max_eq_left r]
    · have r := mul_le_mul_of_nonneg_right h (P.pos i 0).le
      rw [P.Kc,one_mul] at r
      rw [max_eq_right h,P.Kc,max_eq_right r]
  rw [capped,sub_mul,e,mul_assoc,P.Rc,P.c_val]

variable {P} {U S : Finset ι} {p y : ℝ}

theorem Ready.adjust (H : P.Ready U S p y) : Priced Finset.univ P.R P.capped U S p y := by
  apply H.priced.adjust
  · intro i
    exact sub_le_sub (le_max_right 1 (P.K i)) le_rfl
  intro i
  unfold capped gap
  rcases le_total 1 (P.K i) with a|a
  · rw [max_eq_right a]; exact le_max_right _ _
  · rw [max_eq_left a]
    exact le_trans (sub_nonpos.mpr (P.depth_bound i)) (le_max_left _ _)

theorem Ready.strong (H : P.Ready U S p y) {i : ι} (hi : i ∈ S) :
    P.v i 0 ≤ P.v i 2 := by
  have h := H.priced.accept.take i hi
  have n : 0 ≤ cost U y i := by unfold cost; split; exact H.priced.sign; exact le_rfl
  have k : 1 ≤ P.K i := (P.depth_bound i).trans (sub_nonneg.mp (n.trans h))
  simpa [K,le_div_iff₀ (P.pos i 0)] using k

theorem Ready.estimate (_H : P.Ready U S p y) (i j : ι) :
    let target := ((P.d : ℝ) * P.R i + net P.R P.capped U S p y i j +
        charge U S p y j) * P.v i 0
    value (P.raised i) (P.seed U S j) ≤ target ∧
    (i = j → value (P.raised i) (P.seed U S j) = target) := by
  have e : ((P.d : ℝ)*P.R i + net P.R P.capped U S p y i j + charge U S p y j) * P.v i 0 =
      (if j ∈ S then P.raised i 2 else (P.d : ℝ)*big P.v 0 1 i) +
      (flag U j : ℝ)*big P.v 0 1 i := by
    unfold net
    rw [add_assoc,sub_add_cancel,add_mul,add_mul,mul_assoc,P.Rc,ite_mul,ite_mul,
      P.Rc,P.cap_value]
    by_cases u : j ∈ U <;> by_cases s : j ∈ S <;> simp [flag,u,s]
    all_goals ring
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

theorem Ready.prices (H : P.Ready U S p y) :
    Prices P.raised (P.seed U S) 0 (charge U S p y) := by
  apply prices_of_support _ _ P.minimum
  intro i j
  rw [P.a_val]
  have own := (H.estimate i i).2 rfl
  have upper := (H.estimate i j).1
  have net_bound : net P.R P.capped U S p y i j ≤ net P.R P.capped U S p y i i := by
    rw [H.adjust.own (Finset.mem_univ i)]
    exact net_le _ _ _ _ _ _ _ _
  apply le_trans upper
  rw [own,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [net_bound]) (P.pos i 0).le

theorem Ready.floor (H : P.Ready U S p y) (i : ι) :
    (P.d : ℝ) * big P.v 0 1 i ≤ value (P.raised i) (P.seed U S i) ∧
    P.raised i 2 ≤ value (P.raised i) (P.seed U S i) := by
  have nonneg : 0 ≤ charge U S p y i := by
    unfold charge
    split
    · split <;> linarith only [H.lb,H.priced.sign]
    · exact le_rfl
  have own := (H.estimate i i).2 rfl
  rw [H.adjust.own (Finset.mem_univ i)] at own
  have le : max 0 (P.capped i) ≤ rent P.R P.capped p y i + charge U S p y i := by
    unfold rent
    exact le_trans (le_add_of_nonneg_right (le_max_left _ _)) (le_add_of_nonneg_right nonneg)
  rw [own,add_assoc,add_mul,mul_assoc,P.Rc]
  refine ⟨le_add_of_nonneg_right (mul_nonneg ((le_max_left _ _).trans le) (P.pos i 0).le),?_⟩
  have b := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans le) (P.pos i 0).le
  rw [P.cap_value] at b
  linarith only [b]

end EFX.Board
