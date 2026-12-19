import EFX.IntegerCrossEasy
import EFX.IntegerCrossFinal
import EFX.IntegerCrossClip

/-! If the residual B count is smaller than a full G layer, stop at
the last affordable common premium. Surplus savings are absorbed by
the price-fill construction; otherwise the discrete crossing is exact. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense IntegerCross
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j u x : ι}
variable {W V : Finset ι}

variable {z n k l y s : ℕ}


theorem CrossF.from_bound (E : P.Event q t h X i j r) (zr : z < r)
    (strong : ∀ u ∈ P.G, (z:ℝ)*P.rho u - net P q t h X a u ≤ P.bidH q t h z) :
    ∃ y, CrossF.Plan P q t h X a (P.bidD q t h z) z y := by
  let n := P.bidD q t h z
  have room : n ≤ ⌈h⌉₊ := (E.bidD_le z).trans (zr.le.trans (E.bound.trans (ceilQ E)))
  have cap (u) (g : u ∈ P.G) : (z:ℝ)*P.rho u - net P q t h X a u ≤ target h (n+1) :=
    (strong u g).trans (E.bidD_upper z).le
  by_cases prev : P.bidH q t h (z-1) ≤ (n:ℝ)
  · exact ⟨z,rfl,room,le_rfl,E.bidD_lower z,fun _ => prev,fun e => (lt_irrefl _ e).elim,cap⟩
  have ask : ∃ y : ℕ, (n:ℝ) ≤ P.bidH q t h y := ⟨z-1,(lt_of_not_ge prev).le⟩
  let y := Nat.find ask
  have ge : (n:ℝ) ≤ P.bidH q t h y := Nat.find_spec ask
  have ym : y ≤ z-1 := Nat.find_min' ask (lt_of_not_ge prev).le
  refine ⟨y,rfl,room,by omega,?_,?_,fun _ => ge,cap⟩
  · rw [target]; linarith only [ge,Nat.le_ceil h]
  · intro yp
    exact le_of_not_gt (fun e => (Nat.not_le_of_lt (show y-1 < y by omega))
      (Nat.find_min' ask e.le))

namespace CrossG
open Active

theorem priced (M : Mode P q t h X i j r a) (one : (q:ℝ)+1 ≤ h+a)
    (stock : r = w + l*P.G.card) (cw : W.card = w)
    (paid : IntegerCross.Paid P.G P.rho W β) (price : 1 ≤ β) (high : β ≤ h-((q:ℝ)-a))
    (budget : cost P q t h X a + l*P.Gᶜ.card ≤ P.s 0 +
      (W ∩ oldLower P X).card * (⌈h-((q:ℝ)-a)⌉₊ - ⌈h-((q:ℝ)-a)-β⌉₊)) :
    Solvable P.v P.s := by
  let Q := lift P M.support.disc
  have B := lift_book M.toEvent M.support
  have rich (u) (uw : u ∈ W) : β ≤ Q.R u := by
    rw [show Q.R u = P.R u from lift_R _ _ _,← P.rho_in (paid.sub uw)]
    exact paid.takes u uw
  have poor (u) (uw : u ∉ W) : Q.R u ≤ β := by
    rw [show Q.R u = P.R u from lift_R _ _ _]
    by_cases g : u ∈ P.G
    · rw [← P.rho_in g]; exact paid.leaves u g uw
    · rw [P.outside g]; exact price
  have cert := at_price B one paid.sub price rich poor (by linarith only [high])
  have account := pull M.toEvent M.support one cert
  apply account.solvable M.toEvent M.support (l:=l) (by omega)
  rw [translate_cost P h a X _ M.support.disc]
  have sav := price_saves Q q (t+a) (h+a) X price (show W ⊆ Q.G from paid.sub)
  rw [paid_cost] at budget
  rw [show h-((q:ℝ)-a) = h+a-q by ring] at budget
  change Active.paid (lift P M.support.disc) _ _ +
    (W ∩ oldLower P X).card * _ ≤ old P q (t+a) (h+a) X at sav
  unfold Q at sav
  omega

theorem stop_exact (M : Mode P q t h X i j r a) (one : (q:ℝ)+1 ≤ h+a)
    (bare : h ≤ q+t) (step : (promote P q h X a).Nonempty)
    (stock : r = w+l*P.G.card) (_many : 2 ≤ w) (bound : controls P q t h X a w)
    (pay : P.s 0 + m = cost P q t h X a + l*P.Gᶜ.card + (P.Gᶜ ∩ owners X).card)
    (hi : m ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w-(promote P q h X a).card))
    (paid : IntegerCross.Paid P.G P.rho W β) (cw : W.card = w) (price : 1 ≤ β) (high : β ≤ h-((q:ℝ)-a))
    (low : (W ∩ oldLower P X).card * (⌈h-((q:ℝ)-a)⌉₊ - ⌈h-((q:ℝ)-a)-β⌉₊) ≤ m) :
    Solvable P.v P.s := by
  have E := M.toEvent
  have D := crossData E one step
  obtain ⟨U,V,c,p,S,cap,f⟩ := D.limited E.bidD_zero (fun _ _ le => E.bidD_inc le)
    hi paid cw price high low
  let Y := give P q t h X a U V c
  let save := m - P.bidD q t h (w-U.card)
  have pos := Finset.card_pos.mpr (D.someLow.mono S.start)
  have small : V.card ≤ (U ∩ oldLower P X).card * (⌈h-((q:ℝ)-a)⌉₊ - c) := by
    by_cases v : V.Nonempty
    · have hlt : c < ⌈h-((q:ℝ)-a)⌉₊ := Nat.lt_ceil.mpr (by linarith only [S.tie v,S.one])
      exact (Finset.card_le_card S.raised).trans (Nat.le_mul_of_pos_right _ (by omega))
    · rw [Finset.not_nonempty_iff_eq_empty.mp v,Finset.card_empty]
      exact Nat.zero_le _
  simp only [tally] at f
  have budget : save + P.bidD q t h (w-U.card) = m := by unfold save; omega
  obtain ⟨A,B,C⟩ := stocks (t:=t) S
  have G : IntegerCrossG P q t h X a Y save U.card := by
    refine ⟨?_,B,C,fun _ g => (own S E g).1,
      fun _ g _ gx => guard S E M.support bare g gx,
      fun _ f _ gx => outer S E M.support bare f gx⟩
    unfold Y
    omega
  have bid : ∃ y, CrossF.Plan P q t h X a (P.bidD q t h (w-U.card)) (w-U.card) y := by
    have zw : w-U.card < w := by omega
    exact CrossF.from_bound E (show w-U.card < r by omega) (fun _ g => bound.strong E zw g)
  obtain ⟨y,T⟩ := bid
  exact CrossF.close_plan E M.support G T (l:=l) (by omega) (by omega)

end CrossG

theorem Second.limited_cross (T : Second P q t h X r a l w b m)
    (M : Mode P q t h X i j r a)
    (one : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t)
    (step : (promote P q h X a).Nonempty) (small : w ≤ P.G.card)
    (room : (active P.G P.rho (h-((q:ℝ)-a))).card ≤ w)
    (hi : b+1+m+(P.Gᶜ ∩ owners X).card ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w-(promote P q h X a).card)) : Solvable P.v P.s := by
  let v := h-((q:ℝ)-a)
  have eq : active P.G P.rho v = P.G.filter (fun u => v < P.R u) :=
    Finset.filter_congr fun _ g => by rw [P.rho_in g]
  rw [eq] at room
  obtain ⟨W,β,cw,sub,price,rich,poor,disc⟩ := P.bonus_pick (t:=v+1) small
    (show 1 ≤ v by unfold v; linarith) (Or.inr room)
  have high : β ≤ v := disc.resolve_left (by linarith)
  have paid : IntegerCross.Paid P.G P.rho W β := by
    refine ⟨sub,?_,?_⟩
    · intro u uw; rw [P.rho_in (sub uw)]; exact rich u uw
    · intro u g uw; rw [P.rho_in g]; exact poor u uw
  rcases le_total ((W ∩ oldLower P X).card * (⌈v⌉₊ - ⌈v-β⌉₊))
      (b+1+m+(P.Gᶜ ∩ owners X).card) with low|expensive
  · exact CrossG.stop_exact M one bare step T.stock T.pos T.bound
      (by have := T.pay; omega) hi paid cw price high low
  · apply CrossG.priced M one T.stock cw paid price high
    unfold v at expensive
    have := T.pay
    omega

end EFX.Board.Selection
