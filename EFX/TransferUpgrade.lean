import EFX.TransferCount

noncomputable section
namespace EFX.Board.Selection
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r m : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v : ι}

open Dense Upgrade
variable {T U : Finset ι}
namespace Upgrade.Plan
variable (D : Plan P q t h X a T U m)
include D

theorem pay (E : P.Event q t h X i j r) (mem : u ∈ T) :
    h+net P q t h X a u+P.rho u ≤ BidFirst.bill P u (grant P q t h X a T U u) := by
  obtain ⟨g,e,gt⟩ := winner D.sub mem
  have eq := netG E a g (show X u ≠ none by simp [e])
  rw [CrossG.count_low g e,rate,if_pos e] at eq
  rw [grant,if_pos mem,ab_bill]
  push_cast
  linarith only [eq,gt]

theorem improve (E : P.Event q t h X i j r) (u : ι) :
    BidFirst.bill P u (transfer P q t h X a U u) ≤
      BidFirst.bill P u (grant P q t h X a T U u) := by
  by_cases mem : u ∈ T
  · refine le_trans ?_ (D.pay E mem)
    obtain ⟨g,e,_⟩ := winner D.sub mem
    have n : X u ≠ none := by simp [e]
    have hi := height_min g n (D.src.sub (D.more mem)).2
    have cnt := D.src.countR u
    rw [flag,if_pos (D.more mem),Nat.cast_one] at cnt
    rw [transfer,if_neg n,ab_bill]
    push_cast
    linarith only [cnt,hi,netG E a g n]
  exact le_of_eq (by rw [grant,if_neg mem])

theorem adjusted (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (high : (q:ℝ)+1 ≤ h+a) :
    Adjusted P q t h X a (T.card*⌈h-((q:ℝ)-a)⌉₊) T.card m (grant P q t h X a T U) := by
  obtain ⟨s0,s1,s2⟩ := D.stocks
  refine ⟨s0,s1,s2,fun u g => (D.src.base E g).trans (D.improve E u),?_,?_,?_⟩
  · intro z u g
    by_cases mem : u ∈ T
    · exact D.pay E mem
    have eq := Finset.eq_of_subset_of_card_le D.more (by rw [D.card,z,zero_add])
    have ow := D.src.own E g
    rw [← eq,flag,if_neg mem,Nat.cast_zero,sub_zero] at ow
    rw [grant,if_neg mem,← eq]; exact ow
  · intro u g v b
    refine Safe.mono ?_ (D.improve E u)
    rw [grant]
    split
    · apply ab_safe (by simp)
      push_cast
      linarith only [D.src.floorB E S high g]
    exact D.src.guard E S high g b
  · intro u f L safe full v b
    rw [grant]
    split
    · apply ab_safe (by simp)
      push_cast
      linarith only [high,S.lower u f,rhoF f,safe]
    exact D.src.outside E S high f L safe (by rw [D.card]; exact full) b

end Upgrade.Plan

theorem upgrade (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t) {T : Finset ι} (sub : T ⊆ promote P q h X a)
    (m : ℕ) (small : m+T.card ≤ (positiveG P q t h X a).card) :
    ∃ Y, Adjusted P q t h X a (T.card*⌈h-((q:ℝ)-a)⌉₊) T.card m Y := by
  obtain ⟨_,D⟩ := exists_plan high bare sub m small
  exact ⟨_,D.adjusted E S high⟩

theorem upgrade_zero (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t) {T : Finset ι} (sub : T ⊆ promote P q h X a)
    (small : T.card ≤ (positiveG P q t h X a).card) :
    ∃ Y, Adjusted P q t h X a (T.card*⌈h-((q:ℝ)-a)⌉₊) T.card 0 Y ∧
      ∀ v ∈ P.G, Y v = if v ∈ T then ab 0 (q+2) else transfer P q t h X a ∅ v := by
  obtain ⟨U,D⟩ := exists_plan high bare sub 0 (by simpa using small)
  have eq := Finset.eq_of_subset_of_card_le D.more (by rw [D.card,zero_add])
  refine ⟨_,D.adjusted E S high,?_⟩
  intro v _
  by_cases mem : v ∈ T
  · simp [grant,mem]
  simp [grant,transfer,dropA,flag,← eq,mem]

end EFX.Board.Selection
