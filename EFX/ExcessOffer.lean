import EFX.ExcessPromoted
import EFX.LongOffer
import EFX.PromoteStocks

noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Z A B : Finset ι} {Y : Allocation ι}

variable {V : Finset ι}

theorem promoted_fslot (probe : Probe P q t h w y d)
    (F : ∀ v ∉ P.G, Y v = slot h (P.bidD q t h w) y d Z A ∅ v) :
    ∀ v ∉ P.G, regularF h (P.bidD q t h w) w (w-y) (Y v) ∨
    ∃ x y, x+y ≤ 1 ∧ Y v = pair x y := by
  intro v f
  rw [F v f,slot]
  split
  · right
    exact ⟨flag A v,flag ∅ v,by simpa [flag] using flag_le A v,rfl⟩
  left
  have := probe.order
  have := probe.small
  split
  · exact Or.inl ⟨y,by omega,rfl⟩
  exact Or.inr ⟨0,by omega,rfl⟩

theorem offer_count (T : Seats P q t h X a d Z A ∅)
    (ac : A.card + m = (P.Gᶜ ∩ owners X).card)
    (sub : V ⊆ positiveG P q t h X a)
    (gap : (positiveG P q t h X a).card < m+V.card)
    (H : ∀ u ∈ P.G, Y u = if u ∈ V then ab 0 (q+2) else transfer P q t h X a ∅ u)
    (F : ∀ v ∉ P.G, Y v = slot h (P.bidD q t h w) y d Z A ∅ v) :
    P.G.card ≤ ∑ u, bareCount Y u := by
  let U := positiveG P q t h X a
  let L := P.G \ (U \ V)
  let R := (P.Gᶜ ∩ Z) \ A
  have lr : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro i l r
    exact Finset.mem_compl.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp r).1).1
      (Finset.mem_sdiff.mp l).1
  have p : U \ V ⊆ P.G := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have s : P.G.card ≤ (L ∪ R).card := by
    rw [Finset.card_union_of_disjoint lr]
    unfold L R U
    rw [Finset.card_sdiff_of_subset p,Finset.card_sdiff_of_subset sub,
      Finset.card_sdiff_of_subset T.left,T.titles]
    omega
  apply le_trans s
  rw [← sum_flag]
  apply Finset.sum_le_sum
  intro i _
  by_cases mem : i ∈ L ∪ R
  · have val : Y i 0 = 0 := by
      rcases Finset.mem_union.mp mem with l|r
      · obtain ⟨g,n⟩ := Finset.mem_sdiff.mp l
        rw [H i g]
        by_cases v : i ∈ V
        · rw [if_pos v,ab,BidFirst.labels.fst]
        have z : height P q t h X a i = 0 := Nat.eq_zero_of_not_pos fun pos => n
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨g,pos⟩,v⟩)
        rw [if_neg v,transfer]
        split <;> simp [cb,ab,dropA,z,BidFirst.labels.fst]
      obtain ⟨e,na⟩ := Finset.mem_sdiff.mp r
      obtain ⟨ng,c⟩ := Finset.mem_inter.mp e
      rw [F i (Finset.mem_compl.mp ng),slot,if_pos c,pair,BidFirst.labels.fst,flag,if_neg na]
    simp [flag,bareCount,mem,val]
  rw [flag,if_neg mem]
  exact Nat.zero_le _

theorem promoted_count (_E : P.Event q t h X i j r) (high : (q:ℝ)+1 ≤ h+a)
    (_probe : Probe P q t h w y d) (T : Seats P q t h X a d Z A ∅)
    (ac : A.card + m = (P.Gᶜ ∩ owners X).card)
    (sub : V ⊆ promote P q h X a)
    (gap : (positiveG P q t h X a).card < m+V.card)
    (H : ∀ u ∈ P.G, Y u = if u ∈ V then ab 0 (q+2) else transfer P q t h X a ∅ u)
    (F : ∀ v ∉ P.G, Y v = slot h (P.bidD q t h w) y d Z A ∅ v) :
    P.G.card ≤ ∑ u, bareCount Y u :=
  offer_count T ac (sub.trans (promote_ready P q t h X a high)) gap H F

theorem plain_count (T : Seats P q t h X a d Z A ∅)
    (ac : A.card + m = (P.Gᶜ ∩ owners X).card)
    (gap : (positiveG P q t h X a).card < m)
    (H : ∀ u ∈ P.G, Y u = transfer P q t h X a ∅ u)
    (F : ∀ v ∉ P.G, Y v = slot h (P.bidD q t h w) y d Z A ∅ v) :
    P.G.card ≤ ∑ u, bareCount Y u :=
  offer_count T ac (Finset.empty_subset _) (by simpa using gap) (by simpa using H) F

end EFX.Board.Selection.Excess
