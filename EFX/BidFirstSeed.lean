import EFX.BidFirstPolicy

/-! The initial assignment for the second crossing, including all
outside observers before the first B is appended. -/
noncomputable section
namespace EFX.Board.BidFirst
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable (L : P.Ladder q t h X i j r a p d)

variable {Z V : Finset ι}

def work (P : Board ι) (Z V : Finset ι) (b : ι) :=
  P.Gᶜ ∩ (insert b (V ∪ Z))

def start (L : P.Ladder q t h X i j r a p d) (Z V : Finset ι) (b : ι) (z : ℕ) :=
  initial P q t h X a b Z ∅ V (L.height+1) z

include L

theorem short_room (late : h - (⌊h⌋₊ : ℝ) < L.omega) :
    L.height ≤ ⌊h⌋₊ := by
  have := short_depth L late
  have := L.bound
  have := floor_ge L
  omega

theorem short_eq (late : h - (⌊h⌋₊ : ℝ) < L.omega)
    (frac : ⌈h⌉₊ = ⌊h⌋₊+1) :
    ((⌈h⌉₊ - (L.height+1) : ℕ) : ℝ) + L.height = (⌊h⌋₊ : ℝ) := by
  rw [frac,Nat.add_sub_add_right,Nat.cast_sub (short_room L late),sub_add_cancel]

theorem titled (T : Roster P q t h X a b Z) (V : Finset ι) (c : u ∈ Z) :
    guardFloor L (work P Z V b) u ≤ P.K u := by
  have e : h + L.net u = P.K u := T.entitled u c
  unfold guardFloor
  by_cases g : u ∈ P.G
  · rw [if_pos g,e]
  have f : u ∈ work P Z V b := by simp [work,c,g]
  rw [if_neg g,if_pos f]
  linarith only [e,Nat.floor_le (zero_le_one.trans (P.unit.trans L.floor))]

theorem start_paid (V : Finset ι) (late : h - (⌊h⌋₊ : ℝ) < L.omega)
    (frac : ⌈h⌉₊ = ⌊h⌋₊+1) (T : Roster P q t h X a b Z)
    (sel : Selected P q t h X a L.height b z) (u : ι) :
    guardFloor L (work P Z V b) u ≤ bill P u (start L Z V b z u) := by
  unfold start initial
  by_cases c : u ∈ Z
  · rw [if_pos c,cb_bill]
    simpa [flag] using titled L T V c
  rw [if_neg c]
  by_cases g : u ∈ P.G
  · rw [if_pos g,guardFloor,if_pos g,ab_bill]
    exact height_own L.toEvent a g (fun e => c ((T.G u g).mpr e))
  rw [if_neg g,guardFloor,if_neg g]
  by_cases e : u = b
  · subst u
    have w : b ∈ work P Z V b := by simp [work,g]
    rw [if_pos rfl,if_pos w,ab_bill]
    have m : (L.height : ℝ) + L.net b ≤ (z : ℝ)*P.rho b := sel.meets
    linarith only [m,short_eq L late frac]
  have free : L.net u = 0 := T.free u g c e
  rw [if_neg e,ab_bill,free]
  by_cases v : u ∈ V <;> simp [work,g,c,e,v,flag,frac]

theorem weak_title (u : ι) : Safe P u (lowerFloor L u) (cb 0) := by
  have k : P.K u ≤ h + L.net u := L.first_support.title u
  have m : 0 ≤ lowerFloor L u :=
    (zero_le_one.trans (P.one_R u)).trans (lower_floor_one L u)
  unfold Safe
  rw [cb_bill,Nat.cast_zero,zero_mul,zero_add]
  constructor
  · unfold lowerFloor
    split <;> linarith only [k,P.one_R u,Nat.lt_floor_add_one h]
  intro x hx
  rcases labels.cover x with rfl|rfl|rfl
  · simp [cb,labels.fst] at hx
  · simp [cb,labels.snd] at hx
  exact le_add_of_nonneg_left m

theorem start_safe (V : Finset ι) (late : h - (⌊h⌋₊ : ℝ) < L.omega)
    (frac : ⌈h⌉₊ = ⌊h⌋₊+1) (T : Roster P q t h X a b Z)
    (sel : Selected P q t h X a L.height b z) (u v : ι) :
    Safe P u (lowerFloor L u) (start L Z V b z v) := by
  have le : (⌊h⌋₊ : ℝ) + L.net u ≤ lowerFloor L u := by
    unfold lowerFloor
    split
    · exact add_le_add_right (Nat.floor_le (zero_le_one.trans (P.unit.trans L.floor))) _
    exact le_rfl
  unfold start initial
  by_cases c : v ∈ Z
  · rw [if_pos c,show flag (∅ : Finset ι) v = 0 by simp [flag]]
    exact weak_title L u
  rw [if_neg c]
  by_cases g : v ∈ P.G
  · rw [if_pos g]
    exact lower_ordinary L late u g (fun e => c ((T.G v g).mpr e))
  rw [if_neg g]
  by_cases e : v = b
  · rw [if_pos e]
    have t := sel.safe (⌈h⌉₊-(L.height+1)) u
    rw [short_eq L late frac] at t
    exact t.mono le
  rw [if_neg e]
  apply a_safe
  have lt : ((⌈h⌉₊ - flag V v : ℕ) : ℝ) ≤ (⌊h⌋₊ : ℝ) + 1 := by
    exact_mod_cast (show ⌈h⌉₊ - flag V v ≤ ⌊h⌋₊ + 1 by omega)
  linarith only [lt,le,L.net_nn u]

theorem start_shape
    (frac : ⌈h⌉₊ = ⌊h⌋₊+1) (z : ℕ) (f : u ∈ work P Z V b) :
    shape L z 0 (start L Z V b z u) ∨ ∃ y, start L Z V b z u = cb y := by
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
  by_cases e : u = b
  · subst u
    left
    exact ⟨z,by omega,by simp [start,initial,out,c,frac]⟩
  right
  exact ⟨0,by omega,by simp [start,initial,out,c,e,v,flag,frac]⟩

end EFX.Board.BidFirst
