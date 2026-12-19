import EFX.PromoteData
import EFX.FundedPlan

/-! An extra A transfer can replace one unit of F deficit when a
post-promotion bidder cannot cover the full lower positions. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}

namespace Selection
variable {saved bonus : ℕ}

theorem AdjustedFunded.plan (T : AdjustedFunded P q t h X r a saved bonus l w m)
    (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (round : ∀ u ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u)
    (room : m+bonus ≤ (positiveG P q t h X a).card)
    (low : a=0 ∨ ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ (w:ℝ)-a + BidFirst.net P q t h X a u) :
    ∃ m' b y d, m'+b = m + P.bidD q t h w ∧ m'+bonus ≤ (positiveG P q t h X a).card ∧
      Plan P q t h X a b w y (m'+bonus) 0 d := by
  have wq := T.limit E
  let z := P.bidD q t h w
  have space := Finset.card_pos.mpr E.book.openF
  have tgt : target h z ≤ P.bidH q t h w := E.bidD_lower w
  have side := funded_limit (m := m+bonus) T.bound E
  rcases le_or_gt (target h z) (P.bidH q t h (w-1)) with guard|prev
  · obtain ⟨y,d,F⟩ := guarded_plan (m := m+bonus) T.bound wq E S round guard
    exact ⟨_,_,y,d,rfl,room,F⟩
  rcases le_or_gt (z:ℝ) (P.bidH q t h w) with ge|short
  · have upper : P.bidH q t h (w-1) ≤ target h (z+1) := by
      rw [target,Nat.cast_add,Nat.cast_one]
      rw [target] at prev
      linarith only [prev]
    obtain ⟨y,d,F⟩ := spread_plan wq E round space (by simp) ge upper side
    exact ⟨m,z,y,d,rfl,room,F⟩
  have zp : 0 < z := Nat.pos_of_ne_zero (fun eq => by
    rw [eq,Nat.cast_zero] at short
    exact short.not_ge (E.bidH_nn w))
  by_cases ok : m+bonus < (positiveG P q t h X a).card → ell q h a ≤ (w:ℝ)-z
  · obtain ⟨d,f,win⟩ := E.bidH_attained w
    refine ⟨m,z,w,d,rfl,room,f,E.bidD_le _,le_rfl,wq,space,by simp,round,?_,?_,
      by simp,?_,side,by simp⟩
    · linarith only [win,tgt]
    · intro more
      have gap := mul_le_mul_of_nonneg_right (rhoF f)
        (sub_nonneg.mpr (show (w : ℝ) ≤ q by exact_mod_cast wq))
      linarith only [gap,ok more]
    intro u hF
    have bound := E.bidH_ge (w-1) hF
    have wp : 1 ≤ w := zp.trans_le (E.bidD_le _)
    rw [Nat.cast_sub wp,Nat.cast_one] at bound
    linarith only [bound,prev,tgt,short]
  push_neg at ok
  obtain ⟨more,fail⟩ := ok
  have better : (w : ℝ)-a ≤ target h z := by
    unfold ell at fail
    have int : w+⌈h⌉₊ < ⌈h-((q:ℝ)-a)⌉₊+q+z := by
      exact_mod_cast (show (w:ℝ)+⌈h⌉₊ < (⌈h-((q:ℝ)-a)⌉₊:ℝ)+q+z by linarith only [fail])
    have amt : (w:ℝ)+⌈h⌉₊+1 ≤ (⌈h-((q:ℝ)-a)⌉₊:ℝ)+q+z := by exact_mod_cast int
    have nonneg : 0 ≤ h-((q:ℝ)-a) := by linarith only [E.book.base_le,S.disc]
    unfold target
    linarith only [amt,Nat.ceil_lt_add_one nonneg]
  have gd : (↑(z-1 : ℕ) : ℝ) ≤ P.bidH q t h w := by
    rw [Nat.cast_sub (show 1 ≤ z from zp),Nat.cast_one]
    rw [target] at tgt
    linarith only [tgt,ceilGap E]
  have guard : P.bidH q t h (w-1) ≤ target h (z-1+1) := by
    rw [Nat.sub_add_cancel zp]
    exact prev.le
  have suppress (u : ι) (g : u ∈ P.G) :
      (w:ℝ)*P.rho u ≤ target h (z-1+1) + net P q t h X a u + (if m+1+bonus = 0 then 1 else 0) := by
    rw [Nat.sub_add_cancel zp,if_neg (by omega),add_zero]
    rcases low with zero|low
    · have cap := T.bound.strong E (Nat.lt_succ_self w) g
      linarith only [cap,E.bidH_le w,better,zero]
    linarith only [low u g,better]
  obtain ⟨y,d,F⟩ := spread_plan wq E round space (by simp) gd guard suppress
  exact ⟨m+1,z-1,y,d,by change m+1+(z-1) = m+z; omega,by omega,F⟩

end Selection
end EFX.Board
