import EFX.PromotePrice
import EFX.PromoteGuard
import EFX.LongOffer

/-! The post-promotion ordinary G positions have only two shapes: a
surviving lower with its whole A height, or a bare upper. -/
noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e k saved : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Y : Allocation ι}


def keepLow (P : Board ι) (q : ℕ) (h : ℝ) (X : ι → Jump.Pick) (a : ℝ) :=
  oldLower P X \ promote P q h X a

def liftA (P : Board ι) (q : ℕ) (h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (u : ι) :=
  if u ∈ keepLow P q h X a then ⌈h-((q:ℝ)-a)⌉₊ else 0

def liftB (P : Board ι) (q : ℕ) (h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (u : ι) :=
  if u ∈ keepLow P q h X a then q else q+1

theorem lifted_slot (bare : h ≤ q+t) (g : u ∈ P.G) :
    (if u ∈ promote P q h X a then ab 0 (q+2) else transfer P q t h X a ∅ u) =
      gslot X (liftA P q h X a) (liftB P q h X a) 1 u := by
  by_cases p : u ∈ promote P q h X a
  · have low := (Finset.mem_filter.mp (promote_sub _ _ _ _ _ p)).2
    simp [p,gslot,low,liftA,liftB,keepLow]
  rw [if_neg p,gslot,transfer]
  cases x : X u with
  | none => simp
  | some s =>
    cases s
    · simp [liftA,liftB,keepLow,p,CrossG.low_iff g,dropA,flag,x,
        CrossG.height_low g x,CrossG.count_low g x]
    simp [liftA,liftB,keepLow,CrossG.low_iff g,dropA,flag,x,
      CrossG.height_up bare g x,CrossG.count_up g x]

theorem keep_ready (p : u ∈ keepLow P q h X a) :
    P.rho u ≤ ↑⌈h-((q:ℝ)-a)⌉₊ := by
  obtain ⟨low,no⟩ := Finset.mem_sdiff.mp p
  exact le_trans (le_of_not_gt fun gt => no (Finset.mem_filter.mpr ⟨low,gt⟩))
    (Nat.le_ceil _)

theorem lift_paid (c : X u ≠ none) :
    ((q : ℝ)+1+1)*P.rho u ≤
      BidFirst.bill P u (gslot X (liftA P q h X a) (liftB P q h X a) 1 u) := by
  rw [gslot,if_neg c,ab_bill,liftA,liftB]
  by_cases p : u ∈ keepLow P q h X a
  · rw [if_pos p,if_pos p,Nat.cast_add,Nat.cast_one]
    linarith only [keep_ready p]
  simp [p]

theorem lift_limit (high : (q:ℝ)+1 ≤ h+a) (zero : liftA P q h X a u = 0) :
    liftB P q h X a u = q+1 := by
  have small : 0 < ⌈h-((q:ℝ)-a)⌉₊ := Nat.ceil_pos.mpr (by linarith only [high])
  unfold liftA at zero
  rw [liftB,if_neg (fun p => small.ne' ((if_pos p).symm.trans zero))]

theorem old_subset (E : P.Event q t h X i j r)
    (existsP : 0 < (promote P q h X a).card) : 2 ≤ P.G.card := by
  obtain ⟨b,hb⟩ := Finset.card_pos.mp existsP
  obtain ⟨g,low⟩ := Finset.mem_filter.mp (promote_sub _ _ _ _ _ hb)
  apply Nat.le_of_not_gt
  intro small
  have eq := Finset.card_le_one.mp (show P.G.card ≤ 1 by omega) i E.inside b g
  rw [← eq,E.winner] at low
  contradiction

theorem old_gap (high : (q:ℝ)+1 ≤ h+a) (c : u ∈ keepLow P q h X a) :
    (promote P q h X a).card < (positiveG P q t h X a).card := by
  obtain ⟨low,miss⟩ := Finset.mem_sdiff.mp c
  obtain ⟨g,role⟩ := Finset.mem_filter.mp low
  have mem : u ∈ positiveG P q t h X a := Finset.mem_filter.mpr ⟨g,by
    rw [CrossG.height_low g role]
    exact Nat.ceil_pos.mpr (by linarith only [high])⟩
  by_contra bad
  have eq := Finset.eq_of_subset_of_card_le (promote_ready P q t h X a high) (le_of_not_gt bad)
  exact miss (eq.symm ▸ mem)

end EFX.Board.Selection.Excess
