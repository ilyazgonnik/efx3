import EFX.SecondPolicy
import EFX.SecondOrdinary

/-! Starting roster of the shifted second crossing. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

open Selection
variable (L : Frame P q t h X i j r a l w b m)
variable {Z V : Finset ι}

def start (_L : Frame P q t h X i j r a l w b m) (Z V : Finset ι) (d : ι) (z : ℕ) :=
  initial P q t h X a d Z ∅ V (b+1) z

include L

theorem short_eq
    (frac : ⌈h⌉₊ = ⌊h⌋₊+1) :
    ((⌈h⌉₊ - (b+1) : ℕ) : ℝ) + b = (⌊h⌋₊ : ℝ) := by
  rw [frac,Nat.add_sub_add_right,Nat.cast_sub L.room,sub_add_cancel]

theorem titled (T : Roster P q t h X a d Z) (V : Finset ι) (c : u ∈ Z) :
    guardFloor L (work P Z V d) u ≤ P.K u := by
  have e : h + net P q t h X a u = P.K u := T.entitled u c
  unfold guardFloor
  by_cases g : u ∈ P.G
  · rw [if_pos g,e]
  have f : u ∈ work P Z V d := by simp [work,c,g]
  rw [if_neg g,if_pos f]
  linarith only [e,Nat.floor_le (zero_le_one.trans (P.unit.trans L.toEvent.floor))]

theorem start_paid (V : Finset ι)
    (frac : ⌈h⌉₊ = ⌊h⌋₊+1) (T : Roster P q t h X a d Z)
    (sel : Selected P q t h X a b d z) (u : ι) :
    guardFloor L (work P Z V d) u ≤ bill P u (start L Z V d z u) := by
  unfold start initial
  by_cases c : u ∈ Z
  · rw [if_pos c,cb_bill]
    simpa [flag] using titled L T V c
  rw [if_neg c]
  by_cases g : u ∈ P.G
  · rw [if_pos g,guardFloor,if_pos g,ab_bill]
    exact height_own L.toEvent a g (fun e => c ((T.G u g).mpr e))
  rw [if_neg g,guardFloor,if_neg g]
  by_cases e : u = d
  · subst u
    have w : d ∈ work P Z V d := by simp [work,g]
    rw [if_pos rfl,if_pos w,ab_bill]
    have m : (b : ℝ) + net P q t h X a d ≤ (z : ℝ)*P.rho d := sel.meets
    linarith only [m,short_eq L frac]
  have free : net P q t h X a u = 0 := T.free u g c e
  rw [if_neg e,ab_bill,free]
  by_cases v : u ∈ V <;> simp [work,g,c,e,v,flag,frac]

theorem weak_title (u : ι) : Safe P u (L.low u) (cb 0) := by
  have k : P.K u ≤ h + net P q t h X a u := L.first_support.title u
  have m : 0 ≤ L.low u :=
    (zero_le_one.trans (P.one_R u)).trans (L.lower_floor_one u)
  unfold Safe
  rw [cb_bill,Nat.cast_zero,zero_mul,zero_add]
  constructor
  · unfold Frame.low
    split <;> linarith only [k,P.one_R u,Nat.lt_floor_add_one h]
  intro x hx
  rcases labels.cover x with rfl|rfl|rfl
  · simp [cb,labels.fst] at hx
  · simp [cb,labels.snd] at hx
  exact le_add_of_nonneg_left m

theorem start_safe (V : Finset ι)
    (frac : ⌈h⌉₊ = ⌊h⌋₊+1) (T : Roster P q t h X a d Z)
    (sel : Selected P q t h X a b d z) (u v : ι) :
    Covered P l u v (L.low u) (start L Z V d z v) := by
  have le : (⌊h⌋₊ : ℝ) + net P q t h X a u ≤ L.low u := by
    unfold Frame.low
    split
    · exact add_le_add_right (Nat.floor_le (zero_le_one.trans (P.unit.trans L.toEvent.floor))) _
    exact le_rfl
  unfold start initial
  by_cases c : v ∈ Z
  · rw [if_pos c,show flag (∅ : Finset ι) v = 0 by simp [flag]]
    exact Or.inl (weak_title L u)
  rw [if_neg c]
  by_cases g : v ∈ P.G
  · rw [if_pos g]
    exact lower_ordinary L u g (fun e => c ((T.G v g).mpr e))
  rw [if_neg g]
  left
  by_cases e : v = d
  · rw [if_pos e]
    have t := sel.safe (⌈h⌉₊-(b+1)) u
    rw [short_eq L frac] at t
    exact t.mono le
  rw [if_neg e]
  apply a_safe
  have lt : ((⌈h⌉₊ - flag V v : ℕ) : ℝ) ≤ (⌊h⌋₊ : ℝ) + 1 := by
    exact_mod_cast (show ⌈h⌉₊ - flag V v ≤ ⌊h⌋₊ + 1 by omega)
  linarith only [lt,le,L.net_nn u]

theorem start_shape
    (frac : ⌈h⌉₊ = ⌊h⌋₊+1) (z : ℕ) (f : u ∈ work P Z V d) :
    shape L z 0 (start L Z V d z u) ∨ ∃ y, start L Z V d z u = cb y := by
  obtain ⟨g,m⟩ := Finset.mem_inter.mp f
  have out := Finset.mem_compl.mp g
  by_cases c : u ∈ Z
  · right; exact ⟨0,by simp [start,initial,c,flag]⟩
  left
  rcases Finset.mem_insert.mp m with e|m
  · subst u
    left
    refine ⟨z,by omega,?_⟩
    simp [start,initial,out,c,frac]
  have v := (Finset.mem_union.mp m).resolve_right c
  by_cases e : u = d
  · subst u
    left
    exact ⟨z,by omega,by simp [start,initial,out,c,frac]⟩
  right
  exact ⟨0,by omega,by simp [start,initial,out,c,e,v,flag,frac]⟩

end EFX.Board.BidFirst.Shifted
