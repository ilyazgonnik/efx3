import EFX.SecondReadySeats

noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w z m k l s n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {L : Frame P q t h X i j r a l w b m}
variable {U : Finset ι}
variable {Y : Allocation ι}
namespace Launch
variable (H : Launch L d z s U) (Q : State P H.D k n Y)
include H


include Q

theorem short_finish (lt : n < H.D.fuel) (pay : Pay P k Y)
    (cap : H.D.fuel-n ≤ H.T.card + (titles P Y).card)
    (A : supply Y 0 + l*P.Gᶜ.card = P.s 0)
    (B : supply Y 1 + (H.D.fuel-n) + l*P.G.card = P.s 1)
    (C : supply Y 2 = P.s 2) : Solvable P.v P.s := by
  let F := titles P Y
  have disj : Disjoint H.T F := by
    rw [Finset.disjoint_left]
    intro u g f
    exact Finset.mem_compl.mp (Finset.mem_filter.mp f).1 (Finset.mem_sdiff.mp g).1
  have cnt : H.D.fuel-n ≤ (H.T ∪ F).card := by rw [Finset.card_union_of_disjoint disj]; exact cap
  obtain ⟨V,sub,size,ord⟩ := Excess.LongOffer.choose_set (H.T ∪ F) (P.G ∩ owners X)
    (H.reserve.trans Finset.subset_union_left) cnt
  let W := V ∩ P.G
  have wg : W ⊆ H.T := by
    intro u mem
    obtain ⟨v,g⟩ := Finset.mem_inter.mp mem
    exact (Finset.mem_union.mp (sub v)).resolve_right fun f =>
      Finset.mem_compl.mp (Finset.mem_filter.mp f).1 g
  have first : W ⊆ P.G ∩ owners X ∨ P.G ∩ owners X ⊆ W :=
    ord.imp (Finset.inter_subset_left.trans ·)
      (fun le _ hu => Finset.mem_inter.mpr ⟨le hu,(Finset.mem_inter.mp hu).1⟩)
  have cover := H.cover (k := k) (lt_of_le_of_lt (show k*P.G.card ≤ n from Q.spent) lt) wg first
  have eq (u) (g : u ∈ P.G) : addB Y V u = addB (H.D.base k) W u := by
    simp [addB,Q.exactG u g,W,g]
  refine BidFirst.Shifted.close (l := l) (Y := addB Y V)
    (by simp [step_stock,parcel,A]) (by simp [step_stock,parcel,size,B])
    (by simp [step_stock,parcel,C]) ?_
  intro u v
  by_cases mem : v ∈ V
  swap
  · rw [show addB Y V v = Y v by rw [addB,if_neg mem]]
    exact (Q.safe u v).mono (step_bill _ _ _)
  by_cases g : v ∈ P.G
  · by_cases gu : u ∈ P.G
    · rw [eq _ gu,eq _ g]
      exact Or.inl (cover.inside u gu v g)
    rw [show addB Y V v = H.D.base k v + single 1 by rw [addB,if_pos mem,Q.exactG v g]]
    apply Covered.mono _ (step_bill _ _ _)
    rcases cover.guard u gu v g with c|bound
    · rw [c]
      exact Or.inl (Q.title H.rules lt pay u)
    rw [H.rules.increment k v g] at bound
    exact bound.mono ((le_max_left _ _).trans (Q.paid u gu))
  have f := (Finset.mem_union.mp (sub mem)).resolve_left fun h => g (Finset.mem_sdiff.mp h).1
  obtain ⟨y,le,e⟩ := H.f_title Q _ f
  have high := pay v g
  rw [e,cb_bill] at high
  have yk : k ≤ y := by
    exact_mod_cast le_of_mul_le_mul_right
      (show (k:ℝ)*P.rho v ≤ y*P.rho v by linarith only [high]) (P.rho_pos v)
  have same : y = k := by omega
  rw [show addB Y V v = cb k + single 1 by rw [addB,if_pos mem,e,same]]
  exact Or.inl ((Q.title H.rules lt pay u).mono (step_bill _ _ _))

end Launch
end EFX.Board.Selection.Last