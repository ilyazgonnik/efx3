import EFX.TargetPrice
import EFX.MenuPartial

noncomputable section
namespace EFX.Board
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {h p y : ℝ} {U S V D : Finset ι}

def needed (d : ℕ) (h : ℝ) (U S : Finset ι) (p y : ℝ) :=
  due (posted d h U S p y) (h-d)

namespace Menu
variable (H : P.Menu P.d h U S p y)
include H

theorem funded (i : ι) :
    let Y := padded (P.seed U S) 0 (needed P.d h U S p y)
    (P.d : ℝ)*big P.v 0 1 i ≤ value (P.raised i) (Y i) ∧
    P.raised i 2 ≤ value (P.raised i) (Y i) := by
  dsimp only
  rw [padded_value,P.a_val]
  have non := mul_nonneg (Nat.cast_nonneg (needed P.d h U S p y i) (α := ℝ)) (P.pos i 0).le
  constructor
  · have d := H.floor U ∅ i
    rw [P.batch_value] at d
    exact le_add_of_le_of_nonneg (by simpa [flag] using d) non
  by_cases c : i ∈ S
  · rw [seed,if_pos c,value_add,value_single]
    exact (le_add_of_nonneg_right (value_nonneg (P.raised_nonneg i) _)).trans
      (le_add_of_nonneg_right non)
  have l := due_pays (posted P.d h U S p y) (h-P.d) i
  change h-P.d ≤ posted P.d h U S p y i + (needed P.d h U S p y i : ℝ) at l
  rw [posted,if_neg c,add_zero] at l
  linarith only [H.cover i,mul_le_mul_of_nonneg_right l (P.pos i 0).le]

theorem old (i j : ι) (x : Good) (hx : 0 < P.seed U S j x) :
    value (P.raised i) (erase (P.seed U S j) x) ≤
      value (P.raised i) (padded (P.seed U S) 0 (needed P.d h U S p y) i) := by
  apply le_of_add_le_add_right (a := P.raised i x)
  rw [value_erase _ _ _ hx]
  obtain ⟨d,c⟩ := H.funded i
  have b : 0 ≤ big P.v 0 1 i := (P.pos i 0).le.trans (le_max_left _ _)
  have one : big P.v 0 1 i ≤ value (P.raised i) (padded (P.seed U S) 0 (needed P.d h U S p y) i) :=
    (le_mul_of_one_le_left b P.unit).trans d
  have extra : (flag U j : ℝ) * big P.v 0 1 i ≤ big P.v 0 1 i :=
    mul_le_of_le_one_left b (by exact_mod_cast flag_le U j)
  have cover : ∀ z : Good, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  have base (ns : j ∉ S) :
      value (P.raised i) (P.seed U S j) ≤
        value (P.raised i) (padded (P.seed U S) 0 (needed P.d h U S p y) i) + (flag U j : ℝ) * big P.v 0 1 i := by
    rw [seed,if_neg ns,value_add,value_parcel,value_parcel,P.b_val]
    refine add_le_add (le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) d) le_rfl
    split
    · exact (P.b_val i).le
    · rw [P.a_val]; exact le_max_left _ _
  rcases cover x with rfl|rfl|rfl
  · have g : j ∉ P.G := by
      intro m
      simp [P.seed_a,flag,m] at hx
    have ns : j ∉ S := by intro m; simp [P.seed_a,flag,m] at hx
    have out : j ∉ U := fun h => g (H.sub h)
    apply le_trans (base ns)
    exact add_le_add le_rfl (by simpa [flag,out] using P.raised_nonneg i 0)
  · rw [P.b_val]
    by_cases s : j ∈ S
    · rw [seed,if_pos s,value_add,value_single,value_parcel,P.b_val]
      exact add_le_add c extra
    exact (base s).trans (add_le_add le_rfl extra)
  · have s : j ∈ S := by by_contra m; simp [P.seed_c,flag,m] at hx
    rw [seed,if_pos s,value_add,value_single,value_parcel,P.b_val,add_comm]
    exact add_le_add (extra.trans one) le_rfl

theorem high [Nonempty ι] (budget : P.d*(P.Gᶜ \ S).card +
      ∑ i, needed P.d h U S p y i ≤ P.s 0) : Solvable P.v P.s := by
  have exactStock (b : Good) (ne : b ≠ 0) : supply (P.seed U S) b = P.s b := by
    have n : Names 0 1 2 := names_of_distinct (by decide) (by decide) (by decide)
    rcases n.cover b with e|e|e
    · exact (ne e).elim
    · rw [e,P.supply_b,H.B]
    · rw [e,P.supply_c,H.C]
  obtain ⟨Y,c,f,fix⟩ := (H.prices.finish P.raised_nonneg (h-P.d) P.s H.old
    (by rw [P.supply_a]; exact budget) exactStock)
  refine ⟨Y,c,accurate.transfer ?_ f⟩
  intro i b pos
  by_cases e : b = 0
  · rw [e,P.a_val]
  have w := H.precise H.sub ∅
  apply w i b
  rw [batch,padded_fix _ _ _ _ _ e,← fix i b e]
  exact pos

theorem cost_le (unit : h ≤ (P.d : ℝ)+1) :
    ∑ i, needed P.d h U S p y i ≤ (free S U).card := by
  rw [← sum_flag]
  apply Finset.sum_le_sum
  intro i _
  apply Nat.ceil_le.mpr
  have e := H.lb
  have g := H.priced.sign
  by_cases s : i ∈ S <;> by_cases u : i ∈ U <;>
    simp [free,flag,s,u,posted,charge] <;> linarith

theorem unit_case [Nonempty ι] (unit : h ≤ (P.d : ℝ)+1)
    (lo : P.d*(P.Gᶜ \ S).card ≤ P.s 0) : Solvable P.v P.s := by
  rcases le_total (P.s 0) (P.d*(P.Gᶜ \ S).card + (free S U).card) with a|a
  · exact H.partial_layer unit lo a
  exact H.high ((Nat.add_le_add_left (H.cost_le unit) _).trans a)

end Menu
end EFX.Board
