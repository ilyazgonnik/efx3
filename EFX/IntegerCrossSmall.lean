import EFX.IntegerCrossEarlyEnd
import EFX.IntegerCrossLimited
import EFX.SecondCounts
import EFX.SecondStopData

/-! At a short residual inventory the integer crossing may occur even
before common premiums start moving. Select the exact F depth first
and fill the remaining G bonuses on high C owners, then old uppers. -/
noncomputable section
namespace EFX.IntegerCross
variable {ι : Type} [DecidableEq ι]
variable {G L C : Finset ι} {R : ι → ℝ} {v : ℝ} {k : ℕ}

theorem Data.at_start (H : Data G L C R v) (lo : (active L R v).card ≤ k)
    (hi : k ≤ (active G R v).card) :
    ∃ W, Stage G L C R v W ∅ 0 v ∧ W.card = k ∧ W ∩ L = active L R v := by
  let M := active L R v ∪ active C R v
  have sub : M ⊆ active G R v := by
    intro i hi
    rcases Finset.mem_union.mp hi with il|ic
    · exact H.active_sub il
    · obtain ⟨ci,r⟩ := Finset.mem_filter.mp ic
      exact Finset.mem_filter.mpr ⟨H.subC ci,r⟩
  have start : active L R v ⊆ M := Finset.subset_union_left
  have eq (W : Finset ι) (incl : active L R v ⊆ W) (upper : W ⊆ active G R v) :
      W ∩ L = active L R v := by
    ext i
    constructor
    · intro m
      obtain ⟨iw,il⟩ := Finset.mem_inter.mp m
      exact Finset.mem_filter.mpr ⟨il,(Finset.mem_filter.mp (upper iw)).2⟩
    · intro m
      exact Finset.mem_inter.mpr ⟨incl m,(Finset.mem_filter.mp m).1⟩
  rcases le_total k M.card with l|r
  · obtain ⟨W,il,iw,c⟩ := Finset.exists_subsuperset_card_eq start lo l
    have h : W ⊆ active G R v := fun _ a => sub (iw a)
    have u : M ⊆ L ∪ C := Finset.union_subset_union (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
    exact ⟨W,H.early il h (Or.inl fun _ a => u (iw a)),c,eq W il h⟩
  obtain ⟨W,il,iw,c⟩ := Finset.exists_subsuperset_card_eq sub r hi
  have h : active L R v ⊆ W := fun _ a => il (start a)
  exact ⟨W,H.early h iw (Or.inr fun _ a => il (Finset.mem_union_right _ a)),c,eq W h iw⟩

end EFX.IntegerCross

namespace EFX.Board.Selection
open BidFirst Dense IntegerCross BidFirst.Shifted
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m l : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j : ι}

theorem promoted_eq (P : Board ι) (q : ℕ) (h a : ℝ) (X : ι → Jump.Pick) :
    promote P q h X a = intense P q h a X := by
  ext u
  by_cases g : u ∈ P.G
  · simp [promote,active,oldLower,intense,g,P.rho_in g,show h-((q:ℝ)-a)=h+a-q by ring]
  simp [promote,active,oldLower,intense,g]

theorem Second.early_exact (T : Second P q t h X r a l w b m)
    (M : Mode P q t h X i j r a)
    (one : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t)
    (step : (promote P q h X a).Nonempty)
    (small : w ≤ (active P.G P.rho (h-((q:ℝ)-a))).card)
    (cap : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ < b+1+m)
    (hi : b+1+m+(P.Gᶜ ∩ owners X).card ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w-(promote P q h X a).card)) :
    Solvable P.v P.s := by
  have E := M.toEvent
  have D := crossData E one step
  let saved := (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊
  let n := b+1+m+(P.Gᶜ ∩ owners X).card - saved
  have p : 0 < n := by unfold n saved; omega
  obtain ⟨z,nz,le,depth,_,_⟩ := E.bidD_choose p
    (show n ≤ P.bidD q t h (w-(promote P q h X a).card) by unfold n saved; omega)
  have k : (promote P q h X a).card ≤ w-z := by omega
  obtain ⟨U,S,c,inter⟩ := D.at_start k (le_trans (Nat.sub_le w z) small)
  let Y := CrossG.give P q t h X a U ∅ 0
  obtain ⟨A,B,C⟩ := CrossG.stocks (t:=t) S
  rw [inter,Nat.sub_zero,Finset.card_empty,add_zero] at A
  have G : IntegerCrossG P q t h X a Y saved U.card := by
    exact ⟨A,B,C,fun _ g => (CrossG.own S E g).1,
      fun _ g _ gx => CrossG.guard S E M.support bare g gx,
      fun _ f _ gx => CrossG.outer S E M.support bare f gx⟩
  have zw : z < w := by have := Finset.card_pos.mpr step; omega
  obtain ⟨y,Q⟩ := CrossF.from_bound E (show z < r by have := T.stock; omega)
    (fun _ g => T.bound.strong E zw g)
  refine CrossF.close_plan E M.support G Q (l:=l) ?_ (by have := T.stock; omega)
  rw [depth]
  unfold n saved
  have := T.pay
  omega

theorem Second.short_cross (T : Second P q t h X r a l w b m)
    (M : Mode P q t h X i j r a)
    (one : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t)
    (reg : ∀ u ∈ P.G, P.shift q (h+a) u ≠ 0)
    (ne : ∀ u ∈ P.G, P.R u ≠ t+a)
    (step : (promote P q h X a).Nonempty) (small : w ≤ P.G.card)
    (room : b+1+m + P.s 2 ≤ w)
    (hi : b+1+m+(P.Gᶜ ∩ owners X).card ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w-(promote P q h X a).card)) : Solvable P.v P.s := by
  rcases le_or_gt (active P.G P.rho (h-((q:ℝ)-a))).card w with le|lt
  · exact T.limited_cross M one bare step small le hi
  rcases le_or_gt (b+1+m) ((promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊) with cap|cap
  · exact T.early_cross M one reg ne step lt room cap
  · exact T.early_exact M one bare step lt.le cap hi

end EFX.Board.Selection
