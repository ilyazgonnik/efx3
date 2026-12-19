import EFX.Trial
import EFX.FinishCut

noncomputable section
namespace EFX.Board
open Quota Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)

/-- The utility at a G slot relative to u copies of B and before A filling. -/
def netAt (ν : ℕ) (U T : Finset ι) (π : ι → ℝ) (i j : ι) :=
  (if j ∈ U then P.R i else 0) +
    (if j ∈ T then P.gap i - ν * P.R i else 0) - π j

structure Tariff (ν : ℕ) (U T : Finset ι) (π : ι → ℝ) : Prop where
  unit : ν ≤ 1
  sub : U ⊆ P.G
  titles : T ⊆ P.G
  zero : ν = 0 → ∀ i ∈ T, 0 ≤ P.gap i
  nn : ∀ j ∈ P.G, 0 ≤ π j
  ordinary : ∀ j ∈ U, j ∉ T → (ν : ℝ) ≤ π j
  title : ∀ j ∈ U, j ∈ T → 1 - (ν : ℝ) ≤ π j
  floor : ∀ i ∈ P.G, max 0 (P.gap i - ν * P.R i) ≤ P.netAt ν U T π i i
  support : ∀ i ∈ P.G, ∀ j ∈ P.G, P.netAt ν U T π i j ≤ P.netAt ν U T π i i

variable {P} {ν : ℕ} {U T Z : Finset ι} {π : ι → ℝ} {p y : ℝ} {k e : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem rent_lower (R D : ι → ℝ) (p y : ℝ) (i : ι) :
    max 0 (D i) ≤ rent R D p y i := le_add_of_nonneg_right (le_max_left _ _)

theorem normal (Q : Priced P.G P.R P.gap U T p y) (hp : 1 ≤ p) (hy : 0 ≤ p-y) :
    P.Tariff 0 U T (charge U T p y) := by
  have eq (i j : ι) :
      P.netAt 0 U T (charge U T p y) i j = net P.R P.gap U T p y i j := by
    simp [netAt,net]
  refine ⟨by decide,Q.inside,Q.accept.sub,?_,?_,?_,?_,?_,?_⟩
  · intro _ i hi
    have nn : 0 ≤ cost U y i := by unfold cost; split; exact Q.sign; exact le_rfl
    exact nn.trans (Q.accept.take i hi)
  · intro j _
    unfold charge
    split
    · split <;> linarith
    · exact le_rfl
  · intro j ju jt
    simpa [charge,ju,jt] using hy
  · intro j ju jt
    simpa [charge,ju,jt] using hp
  · intro i ig
    rw [eq,Q.own ig]
    simpa using rent_lower P.R P.gap p y i
  · intro i ig j _
    rw [eq,eq,Q.own ig]
    exact net_le _ _ _ _ _ _ _ _

theorem complement (Q : Priced P.G P.R (fun i => P.R i - P.gap i) U T p y)
    (hp : 1 ≤ p) (hy : 0 ≤ p-y) : P.Tariff 1 U (P.G \ T) (charge U T p y) := by
  let D := fun i => P.R i - P.gap i
  have eq (i j : ι) (jg : j ∈ P.G) :
      P.netAt 1 U (P.G \ T) (charge U T p y) i j =
      net P.R D U T p y i j - D i := by
    by_cases m : j ∈ T <;> simp [netAt,net,D,jg,m] <;> ring
  refine ⟨le_rfl,Q.inside,Finset.sdiff_subset,by simp,?_,?_,?_,?_,?_⟩
  · intro j _
    unfold charge
    split
    · split <;> linarith
    · exact le_rfl
  · intro j ju jt
    have m : j ∈ T := Classical.byContradiction fun n =>
      jt (Finset.mem_sdiff.mpr ⟨Q.inside ju,n⟩)
    simpa [charge,ju,m] using hp
  · intro j ju jt
    simpa [charge,ju,(Finset.mem_sdiff.mp jt).2] using hy
  · intro i ig
    rw [eq i i ig,Nat.cast_one,one_mul]
    have e : net P.R D U T p y i i = rent P.R D p y i := Q.own ig
    rw [e]
    have r := rent_lower P.R D p y i
    have f : P.gap i - P.R i = -D i := by unfold D; ring
    rw [f]
    apply max_le
    · exact sub_nonneg.mpr ((le_max_right _ _).trans r)
    · linarith only [(le_max_left 0 (D i)).trans r]
  · intro i ig j jg
    rw [eq i j jg,eq i i ig]
    have e : net P.R D U T p y i i = rent P.R D p y i := Q.own ig
    rw [e]
    exact sub_le_sub (net_le _ _ _ _ _ _ _ _) le_rfl

theorem Tariff.eligible (H : P.Tariff ν U T π) {i : ι} (hi : i ∈ T) : 0 ≤ P.gap i := by
  have h := (show 0 ≤ P.netAt ν U T π i i from
    (le_max_left _ _).trans (H.floor i (H.titles hi)))
  rw [netAt,if_pos hi] at h
  by_cases u : i ∈ U
  · rw [if_pos u] at h
    have nn := H.unit
    rcases Nat.eq_zero_or_pos ν with e|e
    · exact H.zero e i hi
    · have one : ν = 1 := by omega
      rw [one,Nat.cast_one,one_mul] at h
      linarith [H.nn i (H.titles hi)]
  · rw [if_neg u] at h
    have nonneg := mul_nonneg (Nat.cast_nonneg ν (α := ℝ)) (zero_le_one.trans (P.one_R i))
    linarith [H.nn i (H.titles hi)]

end EFX.Board
