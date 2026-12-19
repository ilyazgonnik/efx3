import EFX.DirectPay

noncomputable section
namespace EFX.Board.Selection
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n y : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Z U V : Finset ι}

namespace Direct
variable (F : Frame P q t h X i j r a l w b m)
include F

theorem realize (one : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t)
    (A : Roster P q t h X a d Z)
    (sel : Selected P q t h X a (target h n) d y)
    (nb : n ≤ ⌈h⌉₊) (uz : U ⊆ Z) (sub : V ⊆ tops P q h X a)
    (serve : V.Nonempty → Z ⊆ U)
    (count : n+(promote P q h X a).card*⌈h-((q:ℝ)-a)⌉₊ = b+1+m)
    (total : y+(promote P q h X a).card + U.card + V.card = w) :
    Solvable P.v P.s := by
  let Y := give P q t h X a d Z U V n y
  have own (u : ι) : h + net P q t h X a u ≤ BidFirst.bill P u (Y u) := by
    by_cases e : u ∈ tops P q h X a
    · exact (top_bill F bare e d Z U V n y).1
    unfold Y
    rw [give,if_neg e]
    exact fullOwn F.toEvent A sel nb U u
  obtain ⟨s0,s1,s2⟩ := stocks F.toEvent A bare sub uz nb y
  change supply Y 0 + _ + _ = _ at s0
  change supply Y 1 = _ at s1
  apply BidFirst.close (Y:=Y) (l:=l)
  · have := F.S.pay
    omega
  · rw [F.toEvent.book.stock]
    have := F.S.stock
    omega
  · exact s2
  intro u v
  by_cases e : v ∈ tops P q h X a
  · refine safe_top F u v e d Z U V n y _ (le_trans ?_ (own u))
      (fun p => higher F one bare A (serve p) V n y u (own u))
    rw [Frame.low]
    exact add_le_add (by split <;> [exact le_rfl; exact F.floor]) le_rfl
  unfold Y
  conv_rhs => rw [give,if_neg e]
  exact (fullTargets F.toEvent F.first_support A sel nb U u v).mono (own u)

theorem offer (pos : 0 < y) (cap : y ≤ w)
    (low : P.bidH q t h (y-1) < target h n) (met : target h n ≤ P.bidH q t h y) :
    ∃ d, Selected P q t h X a (target h n) d y := by
  obtain ⟨d,f,eq⟩ := F.toEvent.bidH_attained y
  refine ⟨d,f,pos,?_,?_,?_⟩
  · rw [netF _ _ _ _ _ f]
    linarith only [eq,met]
  · intro u g
    rw [netF _ _ _ _ _ g]
    have e := F.toEvent.bidH_ge (y-1) g
    rw [Nat.cast_sub (show 1 ≤ y from pos),Nat.cast_one] at e
    linarith only [low,e]
  · intro u g
    linarith only [low,F.S.bound.weak F.toEvent pos cap g]

end Direct

theorem direct (F : Frame P q t h X i j r a l w b m)
    (one : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t) {n y : ℕ}
    (count : n+(promote P q h X a).card*⌈h-((q:ℝ)-a)⌉₊ = b+1+m)
    (pos : 0 < n) (ny : n ≤ y) (cap : y+(promote P q h X a).card ≤ w)
    (low : P.bidH q t h (y-1) < target h n) (met : target h n ≤ P.bidH q t h y)
    (room : w ≤ y+P.s 2+(uppers X).card+2*(promote P q h X a).card) :
    Solvable P.v P.s := by
  have yp : 0 < y := pos.trans_le ny
  have yw : y ≤ w := by omega
  have nb := ny.trans (yw.trans (F.width.trans (ceilQ F.toEvent)))
  obtain ⟨d,sel⟩ := Direct.offer F yp yw low met
  obtain ⟨Z,A⟩ := roster_exists F.toEvent a sel.donor
  have quota := A.quota
  have t := Direct.tops_card P q h a X
  let rem := w-(y+(promote P q h X a).card)
  by_cases short : rem ≤ Z.card
  · obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq short
    refine Direct.realize F one bare A sel nb sub (Finset.empty_subset _)
      (fun h => (Finset.not_nonempty_empty h).elim) count ?_
    rw [Finset.card_empty,card]; unfold rem; omega
  have extra : rem-Z.card ≤ (Direct.tops P q h X a).card := by unfold rem; omega
  obtain ⟨V,sub,card⟩ := Finset.exists_subset_card_eq extra
  refine Direct.realize F one bare A sel nb (Finset.Subset.refl Z) sub
    (fun _ => Finset.Subset.refl Z) count ?_
  rw [card]; unfold rem at *; omega

end EFX.Board.Selection
