import EFX.Crossing
import EFX.Check
import Mathlib.Data.Fintype.Sum

namespace EFX.Crossing.Return

variable {ι γ : Type}

/-- Map signed coordinates to actual bundles. Nonnegativity is required by each bridge. -/
def physical (X : Slot) : Bundle := fun p =>
  if p = 0 then X.a.toNat else if p = 1 then X.b.toNat else X.c.toNat

def rows (U : ℤ) (r k : ι → ℤ) (i : ι) (p : Good) : ℤ :=
  if p = 0 then U else if p = 1 then r i else k i

theorem payoff {x : Slot} (hv : x.valid) (U : ℤ) (r k : ι → ℤ) (i : ι) :
    Check.utility (rows U r k i) (physical x) = value U (r i) (k i) x := by
  change (x.a.toNat : ℤ) * U + (x.b.toNat : ℤ) * r i + (x.c.toNat : ℤ) * k i = _
  rw [Int.toNat_of_nonneg hv.1,Int.toNat_of_nonneg hv.2.1,Int.toNat_of_nonneg hv.2.2]
  rfl

theorem fair_bridge {U : ℤ} {r k : ι → ℤ} {X : ι → Slot}
    (hv : ∀ i, (X i).valid) (hf : inside U r k X) :
    EFX.Fair (integralRows (rows U r k)) (fun i => physical (X i)) := by
  apply (fair_iff _ _).mpr
  intro i j p hp
  rw [Check.utility_eq,Check.utility_eq,payoff (hv i),payoff (hv j)]
  unfold integralRows
  suffices hh : value U (r i) (k i) (X j) ≤ value U (r i) (k i) (X i) + rows U r k i p by
    exact_mod_cast hh
  have h := hf i j
  fin_cases p
  · change 0 < (X j).a.toNat at hp
    exact sub_le_iff_le_add.mp (h.1 (by omega))
  · change 0 < (X j).b.toNat at hp
    exact sub_le_iff_le_add.mp (h.2.1 (by omega))
  · change 0 < (X j).c.toNat at hp
    exact sub_le_iff_le_add.mp (h.2.2 (by omega))

variable [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]

theorem total_sum {F : List ι} (allF : ∀ i, i ∈ F) (noF : F.Nodup) (f : ι → ℤ) :
    total f F = ∑ i, f i := by
  have eq : F.toFinset = Finset.univ := by ext i; simp [allF i]
  unfold total
  rw [← List.sum_toFinset f noF,eq]

theorem stock_sum {F : List ι} {A : List γ}
    (allF : ∀ i, i ∈ F) (allG : ∀ j, j ∈ A) (noF : F.Nodup) (noG : A.Nodup)
    (X : Sum ι γ → Slot) (f : Slot → ℤ) :
    Outer.stock F A X f = ∑ i, f (X i) := by
  unfold Outer.stock
  rw [total_sum allF noF,total_sum allG noG,Fintype.sum_sum_type]

omit [DecidableEq ι] in
theorem sum_physical {X : ι → Slot} (hv : ∀ i, (X i).valid)
    (f : Slot → ℤ) (p : Good)
    (he : ∀ x : Slot, x.valid → (physical x p : ℤ) = f x) :
    (supply (fun i => physical (X i)) p : ℤ) = ∑ i, f (X i) := by
  unfold supply
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => he _ (hv i))

/-- Completion of the last incomplete layer, now stated in the same Solvable
predicate as the statement for arbitrary supplies. -/
theorem finish_solvable (P : Pending ι γ) {F : List ι} {A waiting : List γ}
    {fuel L h : ℕ} (s : Bundle)
    (allF : ∀ i, i ∈ F) (allG : ∀ j, j ∈ A) (noF : F.Nodup) (noG : A.Nodup)
    (wait : waiting.Nodup) (old : P.fair (P.join waiting P.X))
    (protectedRows : P.protectedG waiting fuel)
    (low : waiting.length ≤ L+h) (count : L+1+h ≤ withB F P.X)
    (short : fuel < waiting.length)
    (sa : Outer.stock F A (P.join waiting P.X) Slot.a = (s 0 : ℤ))
    (sb : Outer.stock F A (P.join waiting P.X) Slot.b + fuel = (s 1 : ℤ))
    (sc : Outer.stock F A (P.join waiting P.X) Slot.c = (s 2 : ℤ)) :
    Solvable (integralRows (rows P.U P.rowB P.rowC)) s := by
  obtain ⟨X,hv,hf,ha,hb,hc⟩ :=
    P.finish allF allG noF noG wait old protectedRows low count short
  refine ⟨fun i => physical (X i),?_,fair_bridge hv hf⟩
  unfold Complete
  funext p
  apply Nat.cast_injective (R := ℤ)
  have cover : ∀ q : Good, q = 0 ∨ q = 1 ∨ q = 2 := by decide
  rcases cover p with rfl|rfl|rfl
  · rw [sum_physical hv Slot.a 0 (fun x hx => Int.toNat_of_nonneg hx.1),
        ← stock_sum allF allG noF noG]
    exact ha.trans sa
  · rw [sum_physical hv Slot.b 1 (fun x hx => Int.toNat_of_nonneg hx.2.1),
        ← stock_sum allF allG noF noG]
    exact hb.trans sb
  · rw [sum_physical hv Slot.c 2 (fun x hx => Int.toNat_of_nonneg hx.2.2),
        ← stock_sum allF allG noF noG]
    exact hc.trans sc

end EFX.Crossing.Return
