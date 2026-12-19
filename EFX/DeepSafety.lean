import EFX.DeepGuide

/-!
A uniform two-depth test for all deletions. A deletion which leaves C
has at most u-d-ν other items. Any other deletion leaves at most u.
-/
noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)

def init (Z : Finset ι) (u ν : ℕ) (U T : Finset ι) :=
  padded (P.core Z u ν U T) 0 (P.start Z u ν)

theorem slots (Z : Finset ι) (u ν : ℕ) (U T : Finset ι) (i : ι) :
    P.init Z u ν U T i 0 = P.start Z u ν i ∧ P.init Z u ν U T i 1 = P.units u ν U T i ∧
    P.init Z u ν U T i 2 = flag (P.ownersAt Z T) i := by
  simp [init,padded,core,parcel]

variable {P} {Z U T : Finset ι} {u ν : ℕ} {π : ι → ℝ}

namespace Plan
variable (H : P.Plan Z u ν U T π) {i j : ι}
include H

theorem start_size (i : ι) :
    P.start Z u ν i + P.units u ν U T i + flag (P.ownersAt Z T) i ≤ u+1 ∧
    (i ∈ P.ownersAt Z T → P.start Z u ν i + P.units u ν U T i ≤ u-(P.d+ν)+1) := by
  have d := P.depth
  have le := H.depth
  have nu := H.price.unit
  have f := flag_le U i
  by_cases g : i ∈ P.G
  · rw [start,if_pos g]
    by_cases t : i ∈ T
    · rw [H.count_title g t,show flag (P.ownersAt Z T) i = 1 from if_pos ((H.inG g).mpr t)]
      constructor <;> intros <;> omega
    · have no : i ∉ P.ownersAt Z T := fun m => t ((H.inG g).mp m)
      rw [H.count_ordinary g t,show flag (P.ownersAt Z T) i = 0 from if_neg no]
      exact ⟨by omega,fun m => (no m).elim⟩
  · rw [start,if_neg g,units,if_neg g]
    by_cases t : i ∈ Z
    · rw [if_pos t,show flag (P.ownersAt Z T) i = 1 from if_pos ((H.outG g).mpr t)]
      exact ⟨by omega,fun _ => by omega⟩
    · have no : i ∉ P.ownersAt Z T := fun m => t ((H.outG g).mp m)
      rw [if_neg t,show flag (P.ownersAt Z T) i = 0 from if_neg no]
      exact ⟨by omega,fun m => (no m).elim⟩

theorem paid_start (i : ι) :
    let x := P.cost Z u ν U T i i + P.start Z u ν i
    (u : ℝ)*P.R i ≤ x ∧ ((u : ℝ) - P.d - ν)*P.R i + P.Cval i ≤ x := by
  dsimp only
  by_cases g : i ∈ P.G
  · obtain ⟨a,b⟩ := H.bothG g
    rw [start,if_pos g,Nat.cast_zero]
    constructor <;> linarith only [H.price.nn i g,a,b]
  rw [H.costF i g,start,if_neg g,P.outside g,mul_one,mul_one]
  have lim := H.depth
  have un := H.price.unit
  by_cases z : i ∈ Z
  · rw [if_pos z,if_pos z,Nat.cast_sub (by omega : P.d ≤ u)]
    constructor <;> linarith only [H.fStrong g z,Nat.cast_nonneg ν (α := ℝ)]
  · rw [if_neg z,if_neg z,Nat.cast_sub (by omega : ν ≤ u+1),Nat.cast_add,Nat.cast_one]
    have n : (ν : ℝ) ≤ 1 := by exact_mod_cast un
    constructor <;> linarith only [H.fWeak g z,n]

theorem real_floor (i : ι) :
    (u : ℝ)*big P.v 0 1 i ≤ value (P.raised i) (P.init Z u ν U T i) ∧
    ((u-(P.d+ν) : ℕ) : ℝ)*big P.v 0 1 i + P.raised i 2 ≤ value (P.raised i) (P.init Z u ν U T i) := by
  obtain ⟨a,b⟩ := H.paid_start i
  have first := mul_le_mul_of_nonneg_right a (P.pos i 0).le
  have second := mul_le_mul_of_nonneg_right b (P.pos i 0).le
  rw [mul_assoc,P.Rc,add_mul] at first
  rw [add_mul,mul_assoc,P.Rc,P.c_scale,add_mul] at second
  rw [init,padded,value_add,P.core_cost,value_parcel,P.a_val,Nat.cast_sub H.depth,
    Nat.cast_add,← sub_sub]
  exact ⟨first,second⟩

theorem fair : Fair P.raised (P.init Z u ν U T) := by
  intro i j p hp
  let x := erase (P.init Z u ν U T j) p
  have plus := erased_plus (P.init Z u ν U T j) p hp
  have a : x 0 + single p 0 = P.start Z u ν j :=
    (congrFun plus 0).trans (P.slots Z u ν U T j).1
  have b : x 1 + single p 1 = P.units u ν U T j :=
    (congrFun plus 1).trans (P.slots Z u ν U T j).2.1
  have c : x 2 + single p 2 = flag (P.ownersAt Z T) j :=
    (congrFun plus 2).trans (P.slots Z u ν U T j).2.2
  have names : Names 0 1 2 := names_of_distinct (by decide) (by decide) (by decide)
  have one : single p 0 + single p 1 + single p 2 = 1 := by
    rcases names.cover p with e|e|e <;> simp [e,single]
  obtain ⟨sz,sm⟩ := H.start_size j
  obtain ⟨f,g⟩ := H.real_floor i
  have pos : 0 ≤ big P.v 0 1 i := (P.pos i 0).le.trans (le_max_left _ _)
  have ab : (x 0 : ℝ)*P.raised i 0 + (x 1 : ℝ)*P.raised i 1 ≤
      ((x 0 : ℝ) + x 1)*big P.v 0 1 i := by
    rw [P.a_val,P.b_val,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)) le_rfl
  change value (P.raised i) x ≤ _
  rw [names.utility]
  by_cases z : x 2 = 0
  · rw [z,Nat.cast_zero,zero_mul,add_zero]
    have le : (x 0 : ℝ) + x 1 ≤ u := by exact_mod_cast (show x 0+x 1 ≤ u by omega)
    exact ab.trans ((mul_le_mul_of_nonneg_right le pos).trans f)
  · have bn := flag_le (P.ownersAt Z T) j
    have mem : j ∈ P.ownersAt Z T := by
      by_contra m
      rw [show flag (P.ownersAt Z T) j = 0 from if_neg m] at c
      omega
    have bound := sm mem
    have le : (x 0 : ℝ)+x 1 ≤ ((u - (P.d+ν) : ℕ) : ℝ) := by
      exact_mod_cast (show x 0+x 1 ≤ u - (P.d+ν) by omega)
    rw [show x 2 = 1 by omega,Nat.cast_one,one_mul]
    exact (add_le_add (ab.trans (mul_le_mul_of_nonneg_right le pos)) le_rfl).trans g

end Plan
end EFX.Board
