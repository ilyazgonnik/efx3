import EFX.DirectPay

/-! After the promotions spend all remaining B copies on one F position.
The maximizing row need only attain the lower integer floor. Every
other row pays the full price, including the former C recipients. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m l y : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Z : Finset ι}

namespace Direct
variable (F : Frame P q t h X i j r a l w b m)
include F

theorem all_owned (bare : h ≤ q+t) (A : Roster P q t h X a d Z)
    (meets : (b:ℝ)+net P q t h X a d ≤ (y:ℝ)*P.rho d) (u : ι) :
    let Y := give P q t h X a d Z ∅ ∅ (b+1) y
    F.low u ≤ BidFirst.bill P u (Y u) ∧
    (u ≠ d → h + net P q t h X a u ≤ BidFirst.bill P u (Y u)) := by
  dsimp only
  have hi : F.low u ≤ h + net P q t h X a u := by
    unfold Frame.low
    split
    · exact le_rfl
    exact add_le_add F.floor le_rfl
  by_cases e : u = d
  · subst u
    have no : d ∉ tops P q h X a := fun s => A.outside (topG F.toEvent s).1
    rw [give,if_neg no,initial,if_neg A.openD,if_neg A.outside,if_pos rfl,ab_bill,
      Frame.low,if_neg A.outside]
    exact ⟨by linarith only [meets,short_eq F F.full],fun ne => (ne rfl).elim⟩
  suffices h + net P q t h X a u ≤ BidFirst.bill P u (give P q t h X a d Z ∅ ∅ (b+1) y u) from
    ⟨hi.trans this,fun _ => this⟩
  by_cases top : u ∈ tops P q h X a
  · exact (top_bill F bare top d Z ∅ ∅ (b+1) y).1
  rw [give,if_neg top,initial]
  by_cases c : u ∈ Z
  · rw [if_pos c,cb_bill,A.entitled u c]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (P.rho_pos _).le)
  rw [if_neg c]
  by_cases g : u ∈ P.G
  · rw [if_pos g,ab_bill]
    exact height_own F.toEvent a g (fun x => c ((A.G u g).mpr x))
  rw [if_neg g,if_neg e,ab_bill,A.free u g c e]
  simpa [flag] using Nat.le_ceil h

theorem all_guard (pos : 0 < y) (le : y ≤ w) (hi : P.bidH q t h y < target h (b+1))
    (u : ι) :
    Safe P u (h + net P q t h X a u) (ab (⌈h⌉₊-(b+1)) y) := by
  have bp : b+1 ≤ ⌈h⌉₊ := by rw [F.full]; exact Nat.succ_le_succ F.room
  have eq := targetEq bp
  by_cases g : u ∈ P.G
  · have side := F.S.bound.weak F.toEvent pos le g
    have mono := (F.toEvent.bidH_inc (Nat.sub_le y 1)).1
    apply ab_safe
    · intro _; linarith only [side,mono,hi,eq]
    linarith only [side,mono,hi,eq,rhoG g]
  have top := F.toEvent.bidH_ge y g
  rw [netF _ _ _ _ _ g]
  apply ab_safe
  · intro _; linarith only [top,hi,eq]
  linarith only [top,hi,eq,P.rho_pos u]

theorem all_covered (bare : h ≤ q+t) (A : Roster P q t h X a d Z)
    (pos : 0 < y) (le : y ≤ w) (hi : P.bidH q t h y < target h (b+1))
    (meets : (b:ℝ)+net P q t h X a d ≤ (y:ℝ)*P.rho d) (u v : ι) :
    let Y := give P q t h X a d Z ∅ ∅ (b+1) y
    Covered P l u v (BidFirst.bill P u (Y u)) (Y v) := by
  dsimp only
  obtain ⟨own,other⟩ := all_owned F bare A meets u
  by_cases equal : u = v
  · subst v
    left
    refine ⟨le_add_of_nonneg_right (zero_le_one.trans (P.one_R u)),fun p _ => ?_⟩
    apply le_add_of_nonneg_right
    apply nonneg_of_mul_nonneg_left _ (P.pos u 0)
    rw [row_scale]
    exact (P.pos u p).le
  by_cases e : v ∈ tops P q h X a
  · exact Or.inl (safe_top F u v e d Z ∅ ∅ (b+1) y _ own
      (fun k => (Finset.not_nonempty_empty k).elim))
  have data : give P q t h X a d Z ∅ ∅ (b+1) y v =
      initial P q t h X a d Z ∅ ∅ (b+1) y v := if_neg e
  rw [data,initial]
  by_cases c : v ∈ Z
  · rw [if_pos c,show flag (∅ : Finset ι) v = 0 by simp [flag]]
    exact Or.inl ((BidFirst.Shifted.weak_title F u).mono own)
  rw [if_neg c]
  by_cases g : v ∈ P.G
  · rw [if_pos g]
    exact (lower_ordinary F u g (fun e => c ((A.G v g).mpr e))).mono own
  rw [if_neg g]
  left
  by_cases vd : v = d
  · rw [if_pos vd]
    exact (all_guard F pos le hi u).mono (other (fun z => equal (z.trans vd.symm)))
  rw [if_neg vd,show flag (∅ : Finset ι) v = 0 by simp [flag],Nat.sub_zero]
  have start : (⌊h⌋₊:ℝ) + net P q t h X a u ≤ F.low u := by
    rw [Frame.low]
    split
    · exact add_le_add F.floor le_rfl
    exact le_rfl
  apply a_safe
  rw [F.full,Nat.cast_succ]
  linarith only [F.net_nn u,start,own]

end Direct

theorem all_bid (F : Frame P q t h X i j r a l w b m)
    (_one : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t)
    (count : (promote P q h X a).card*⌈h-((q:ℝ)-a)⌉₊ = m)
    (small : (promote P q h X a).card < w)
    (low : (b:ℝ) ≤ P.bidH q t h (w-(promote P q h X a).card))
    (hi : P.bidH q t h (w-(promote P q h X a).card) < target h (b+1)) :
    Solvable P.v P.s := by
  let y := w-(promote P q h X a).card
  have pos : 0 < y := Nat.sub_pos_of_lt small
  have le : y ≤ w := Nat.sub_le _ _
  obtain ⟨d,f,top⟩ := F.toEvent.bidH_attained y
  obtain ⟨Z,A⟩ := roster_exists F.toEvent a f
  have meets : (b:ℝ)+net P q t h X a d ≤ (y:ℝ)*P.rho d := by
    rw [netF _ _ _ _ _ f]
    change (b:ℝ) ≤ P.bidH q t h y at low
    linarith only [low,top]
  have bp : b+1 ≤ ⌈h⌉₊ := by rw [F.full]; exact Nat.succ_le_succ F.room
  obtain ⟨nA,nB,nC⟩ := Direct.stocks F.toEvent A bare (Finset.empty_subset _)
    (Finset.empty_subset _) bp y
  refine BidFirst.Shifted.close (l:=l) ?_ ?_ nC (Direct.all_covered F bare A pos le hi meets)
  · have := F.S.pay
    omega
  rw [nB,Finset.card_empty,b_count F.toEvent.choice,F.toEvent.stock]
  have := F.S.stock
  unfold y
  omega

end EFX.Board.Selection
