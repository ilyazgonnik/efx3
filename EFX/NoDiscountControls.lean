import EFX.NoDiscountBid
import EFX.ReserveHigh
import EFX.Discount

/-! A budget of q copies of A per ordinary F position allows the original
surpluses throughout the first r-1 B offers. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r x y z : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d u : ι}

variable {R : ℕ}

namespace BidFirst.controls
variable (C : controls P q t h X a R)
include C

theorem down (le : z ≤ R) : controls P q t h X a z := by
  obtain ⟨b,f,win⟩ := C
  refine ⟨b,f,?_⟩
  intro v g
  have e := win v g
  rw [mixedBid] at e ⊢
  have inc := mul_le_mul_of_nonneg_left ((rhoF f).trans (rhoG g))
    (sub_nonneg.mpr (show (z : ℝ) ≤ R by exact_mod_cast le))
  linarith only [inc,e]

theorem weak (E : P.Event q t h X i j r) (zp : 0 < z) (le : z ≤ R) (g : u ∈ P.G) :
    (z : ℝ)*P.rho u - net P q t h X a u ≤ 1 + P.bidH q t h (z-1) := by
  obtain ⟨b,f,win⟩ := C.down le
  have e := win u g
  rw [mixedBid,P.outside f] at e
  have m := E.bidH_ge (z-1) f
  rw [Nat.cast_sub (show 1 ≤ z from zp),Nat.cast_one] at m
  linarith only [m,e]

theorem strong (E : P.Event q t h X i j r) (lt : z < R) (g : u ∈ P.G) :
    (z : ℝ)*P.rho u - net P q t h X a u ≤ P.bidH q t h z := by
  have e := C.weak E (Nat.succ_pos z) lt g
  rw [Nat.succ_sub_one,Nat.cast_succ] at e
  linarith only [e,rhoG g]

end BidFirst.controls

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)
include L

theorem plain_support : Support P q t h X 0 := by
  refine ⟨le_rfl,?_,?_⟩
  · intro v g e
    exact add_le_add le_rfl L.disc |>.trans (L.slack v g e)
  intro v f
  exact (L.first_support.lower v f).trans (sub_le_sub_left L.disc _)

/-- Test the penultimate bid at its global maximizer. A lower G maximizer
would already close the allocation by the reserve construction. -/
theorem penultimate_controls (paid : q*(P.Gᶜ \ owners X).card ≤ P.s 0)
    (no : ¬ Solvable P.v P.s) : controls P q t h X 0 (r-1) := by
  obtain ⟨b,_,best⟩ := Finset.exists_max_image Finset.univ (P.mixedBid q t h (r-1))
    (show Finset.univ.Nonempty from ⟨i,Finset.mem_univ _⟩)
  have top (v : ι) := best v (Finset.mem_univ _)
  by_cases g : b ∈ P.G
  · by_cases low : X b = some false
    · have m : P.MatchG q t h X r b (r-1) := ⟨g,by simp [useCount,low],top⟩
      exact (no (L.toEvent.g_high L.many m paid)).elim
    obtain ⟨c,f,win⟩ := L.first_controls (Nat.sub_le r 1)
    have e := win b g
    rw [BidFirst.net,if_neg (fun h => low h.2),add_zero,← bid_in g] at e
    refine ⟨c,f,?_⟩
    intro v gv
    simpa [BidFirst.net,bid_in gv] using (top v).trans e
  refine ⟨b,g,?_⟩
  intro v gv
  simpa [BidFirst.net,bid_in gv] using top v

/-- With no lower G position there is no surcharge on the G surplus. -/
theorem plain_controls (paid : q*(P.Gᶜ \ owners X).card ≤ P.s 0)
    (no : ¬ Solvable P.v P.s)
    (cap : R < r ∨ R ≤ r ∧ ¬∃ u ∈ P.G, X u = some false) :
    controls P q t h X 0 R := by
  rcases cap with lt|⟨le,none⟩
  · exact (L.penultimate_controls paid no).down (by omega)
  obtain ⟨b,f,win⟩ := L.first_controls le
  refine ⟨b,f,?_⟩
  intro v gv
  have ne : X v ≠ some false := fun e => none ⟨v,gv,e⟩
  simpa [BidFirst.net,ne] using win v gv

theorem plain_weak (paid : q*(P.Gᶜ \ owners X).card ≤ P.s 0)
    (no : ¬ Solvable P.v P.s) (zp : 0 < z)
    (cap : z < r ∨ z ≤ r ∧ ¬∃ u ∈ P.G, X u = some false) (g : u ∈ P.G) :
    (z : ℝ)*P.rho u - P.surplus q t h u ≤ 1 + P.bidH q t h (z-1) := by
  simpa [BidFirst.net] using (L.plain_controls paid no cap).weak L.toEvent zp le_rfl g

theorem plain_strong (paid : q*(P.Gᶜ \ owners X).card ≤ P.s 0)
    (no : ¬ Solvable P.v P.s)
    (cap : z+1 < r ∨ z+1 ≤ r ∧ ¬∃ u ∈ P.G, X u = some false) (g : u ∈ P.G) :
    (z : ℝ)*P.rho u - P.surplus q t h u ≤ P.bidH q t h z := by
  simpa [BidFirst.net] using
    (L.plain_controls paid no cap).strong L.toEvent (Nat.lt_succ_self z) g

end Ladder
end EFX.Board
