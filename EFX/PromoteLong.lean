import EFX.PromoteSlots
import EFX.ExcessPromoted
import EFX.ExcessOffer

/-! A promoted long entry to circulation on the F positions. -/
noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e k saved : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Y : Allocation ι}


theorem promoted_offer (M : Mode P q t h X i j r a)
    (D : AdjustedTransfer P q t h X r a saved (promote P q h X a).card l w m)
    (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t) (above : (q:ℝ)<h)
    (choice : a=0 ∨ P.s 0 < P.originalCost q t h X)
    (bp : 0 < (promote P q h X a).card)
    (small : saved < (P.Gᶜ ∩ owners X).card)
    (gap : (positiveG P q t h X a).card < m+(promote P q h X a).card)
    (probe : Probe P q t h w y d) (long : m < w-y)
    (G : Adjusted P q t h X a saved (promote P q h X a).card 0 Y)
    (given : ∀ v ∈ P.G, Y v = if v ∈ promote P q h X a then ab 0 (q+2)
      else transfer P q t h X a ∅ v) :
    ∃ J : Allocation ι,
      LongOffer P q t h X a w (w-y) (liftA P q h X a) (liftB P q h X a) J ∧
      supply J 0 + l*P.Gᶜ.card = P.s 0 ∧ supply J 1 + (w-y) + l*P.G.card = P.s 1 ∧
      supply J 2 = P.s 2 := by
  have E := M.toEvent
  have wq := D.toAdjustedFunded.limit E
  have gp := old_subset E bp
  have room := Finset.card_le_card (promote_ready P q t h X a high)
  have mp : 0 < m := by omega
  have full (k : ℕ) (fits : k*P.G.card ≤ w-y)
      (under : (promote P q h X a).card < (positiveG P q t h X a).card)
      (u : ι) (f : u ∉ P.G) :
      (⌈h⌉₊:ℝ)-q+ell q h a+q*P.rho u+(k:ℝ)*P.rho u ≤ h+P.surplus q t h u := by
    have limit := D.layer_price M bare choice bp under gap small
    have kk : 2*k ≤ w-y := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left k gp).trans fits
    exact full_cap E wq f (probe.layer_room E long mp limit kk)
  obtain ⟨Z,A,J,T,ac,H,F,floor,safe,cnt⟩ := long_adjusted M D probe G
    (fun under u f => by simpa using full 0 (by simp) under u f)
  have shape (v : ι) (g : v ∈ P.G) : J v =
      if v ∈ promote P q h X a then ab 0 (q+2) else transfer P q t h X a ∅ v :=
    (H v g).trans (given v g)
  have slotG (v : ι) (g : v ∈ P.G) :
      J v = gslot X (liftA P q h X a) (liftB P q h X a) 1 v :=
    (shape v g).trans (lifted_slot bare g)
  have bareSafe (k : ℕ) (fits : k+1 ≤ w-y) (u : ι) (f : u ∉ P.G) (v : ι)
      (z : liftA P q h X a v = 0) :
      Safe P u (h+P.surplus q t h u)
        (ab (liftA P q h X a v) (liftB P q h X a v+(k+1))) := by
    rw [z,lift_limit high z]
    exact bare_cap E wq f above (by have := probe.order; omega)
  refine ⟨J,⟨D.bound,?_,Nat.sub_le _ _,promoted_count E high probe T ac
    (Finset.Subset.refl _) gap shape F,slotG,promoted_fslot probe F,safe,?_,?_,?_,?_,?_,?_⟩,cnt⟩
  · have := D.stock
    have := E.bound
    omega
  · intro u f
    simpa [netF _ _ _ _ _ f] using floor u
  · intro u g
    rw [H u g]
    exact G.full rfl u g
  · intro u _ _
    unfold liftB
    have := E.book.depth
    split <;> omega
  · intro v _ _ z
    refine ⟨lift_limit high z,?_⟩
    intro u g ne
    rw [slotG u g]
    exact lift_paid ne
  · intro k kp fits u f v _ _
    by_cases low : v ∈ keepLow P q h X a
    · have cap := full k fits (old_gap high low) u f
      rw [liftA,liftB,if_pos low,if_pos low]
      unfold ell at cap
      apply ab_safe
      · intro _
        push_cast
        linarith only [cap,rhoF f]
      push_cast
      linarith only [cap]
    have kk := Nat.mul_le_mul_left k gp
    exact bareSafe k (by omega) u f v (if_neg low)
  intro k _ fits u f v _ _ z
  have kk := Nat.mul_le_mul_left (k-1) gp
  exact bareSafe k (by omega) u f v z

end EFX.Board.Selection.Excess
