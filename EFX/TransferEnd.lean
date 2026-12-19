import EFX.TransferGuard
import EFX.TransferOuter

noncomputable section
namespace EFX.Board.Selection
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r m : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v : ι}

theorem makeLayer (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (high : (q:ℝ)+1 ≤ h+a) (m : ℕ) (small : m ≤ (positiveG P q t h X a).card) :
    ∃ Y, LayerG P q t h X a m Y := by
  let G := positiveG P q t h X a
  let f := fun u => (height P q t h X a u : ℝ)+rate q t X a u
  have base : Quota.Top G f ∅ := ⟨Finset.empty_subset _,by simp⟩
  obtain ⟨U,_,card,top⟩ := base.extend (by simp) small
  have T : Released P q t h X a U := ⟨top⟩
  subst m
  obtain ⟨s0,s1,s2⟩ := T.stocks
  refine ⟨_,s0,s1,s2,fun _ g => T.base E g,?_,fun _ g _ b => T.guard E S high g b,
    fun _ f L lo full _ b => T.outside E S high f L lo full b⟩
  intro zero u g
  have eq := Finset.card_eq_zero.mp zero
  simpa only [eq,Dense.flag,Finset.notMem_empty,if_false,Nat.cast_zero,sub_zero] using T.own E g

end EFX.Board.Selection
