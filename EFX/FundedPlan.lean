import EFX.FundedData

noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w y m e l : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Y : Allocation ι} {Z V : Finset ι}

/-- If the bid reaches the integer b, choose its first crossing and
reserve that quantity of B for the winner. Further B goes to sources. -/
theorem spread_plan (wq : w ≤ q)
    (E : P.Event q t h X i j r)
    (round : ∀ u ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u)
    (room : e < (P.Gᶜ \ owners X).card)
    (upper : 0 < e → m = 0)
    (ge : (b:ℝ) ≤ P.bidH q t h w)
    (le : P.bidH q t h (w-1) ≤ target h (b+1))
    (side : ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ target h (b+1) + net P q t h X a u +
      (if m = 0 then 1 else 0)) :
    ∃ y d, Plan P q t h X a b w y m e d := by
  classical
  have yes : ∃ z, (b:ℝ) ≤ P.bidH q t h z := ⟨w,ge⟩
  let y := Nat.find yes
  have met : (b:ℝ) ≤ P.bidH q t h y := Nat.find_spec yes
  have small : y ≤ w := Nat.find_min' yes ge
  obtain ⟨d,f,k⟩ := E.bidH_attained y
  have win : (b:ℝ) + P.surplus q t h d ≤ y * P.rho d := by linarith only [met,k]
  refine ⟨y,d,f,by exact_mod_cast met.trans (E.bidH_le y),small,wq,room,upper,round,
    ?_,?_,fun _ => win,?_,side,fun _ => ⟨met,le⟩⟩
  · unfold target
    linarith only [win,Nat.le_ceil h]
  · intro _
    linarith only [win,round d f]
  intro u o
  by_cases z : y = 0
  · rw [z,Nat.cast_zero]
    linarith only [P.rho_pos u,Nat.cast_nonneg b (α := ℝ),P.surplus_nn q t h u]
  have prev : P.bidH q t h (y-1) < (b:ℝ) :=
    lt_of_not_ge (fun e => (Nat.not_le_of_lt (show y-1 < y by omega)) (Nat.find_min' yes e))
  have g := E.bidH_ge (y-1) o
  rw [Nat.cast_sub (show 1 ≤ y by omega),Nat.cast_one] at g
  linarith only [prev,g]

theorem Spread.plan (T : Spread P q t h X r a l w b e)
    (E : P.Event q t h X i j r)
    (round : ∀ u ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u) :
    ∃ y d, Plan P q t h X a b w y 0 e d := by
  refine spread_plan (by have := T.stock; have := E.bound; omega) E round T.room (fun _ => rfl) T.lower T.upper ?_
  intro u g
  rw [if_pos rfl]
  linarith only [T.bound.weak E T.pos (Nat.le_succ w) g,T.upper]

theorem funded_limit (ctrl : controls P q t h X a (w+1))
    (E : P.Event q t h X i j r) (u : ι) (g : u ∈ P.G) :
    (w:ℝ)*P.rho u ≤ target h (P.bidD q t h w+1)+net P q t h X a u +
      (if m = 0 then 1 else 0) := by
  have cap := ctrl.strong E (Nat.lt_succ_self w) g
  have hi := E.bidD_upper w
  split <;> linarith only [cap,hi]

/-- A maximizer at w−1 pays the unchanged lower G positions. The
discounted lower offer directly supplies the needed extra unit. -/
theorem guarded_plan (ctrl : controls P q t h X a (w+1)) (wq : w ≤ q)
    (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (round : ∀ u ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u)
    (guard : target h (P.bidD q t h w) ≤ P.bidH q t h (w-1)) :
    ∃ y d, Plan P q t h X a (P.bidD q t h w) w y m 0 d := by
  have room := Finset.card_pos.mpr E.book.openF
  have side := funded_limit (m := m) ctrl E
  by_cases wp : 0 < w
  case neg =>
    have zero := Nat.eq_zero_of_not_pos wp
    refine spread_plan wq E round room (by simp) ?_ ?_ side
    · rw [zero,E.bidD_zero,Nat.cast_zero,E.bidH_zero]
    rw [zero,E.bidD_zero,Nat.zero_sub,E.bidH_zero]
    simpa [E.bidD_zero,E.bidH_zero] using (E.bidD_upper 0).le
  rcases le_or_gt (P.bidH q t h (w-1)) (P.bidD q t h w : ℝ) with le|lt
  · obtain ⟨d,f,best⟩ := E.bidH_attained (w-1)
    rw [Nat.cast_sub (show 1 ≤ w from wp),Nat.cast_one] at best
    refine ⟨w,d,f,E.bidD_le w,le_rfl,wq,room,by simp,round,?_,?_,by simp,?_,side,by simp⟩
    · linarith only [guard,best,P.rho_pos d]
    · intro _
      have p : 0 ≤ h-((q:ℝ)-a) := by linarith only [S.disc,E.book.base_le]
      rw [target] at guard
      unfold ell
      linarith only [Nat.ceil_lt_add_one p,S.lower d f,guard,best]
    intro u o
    have prev := E.bidH_ge (w-1) o
    rw [Nat.cast_sub (show 1 ≤ w from wp),Nat.cast_one] at prev
    linarith only [prev,le]
  exact spread_plan wq E round room (by simp)
    (lt.le.trans (E.bidH_inc (Nat.sub_le w 1)).1)
    ((E.bidH_inc (Nat.sub_le w 1)).1.trans (E.bidD_upper w).le) side

end EFX.Board.Selection
