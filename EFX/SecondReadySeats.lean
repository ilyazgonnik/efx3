import EFX.SecondReadyFinal
import EFX.FundedReadyEnd
import EFX.LongFree
import EFX.PromoteCounts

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


theorem reserve : P.G ∩ owners X ⊆ H.T := by
  intro v mem
  obtain ⟨g,c⟩ := Finset.mem_inter.mp mem
  have title := (mem_owners X v).mp c
  refine Finset.mem_sdiff.mpr ⟨g,?_⟩
  intro pos
  have e := (Finset.mem_filter.mp (Finset.mem_sdiff.mp pos).1).2
  simp [height,title] at e

include Q

theorem title_count (stock : supply Y 2 = P.s 2) :
    (titles P Y).card = (P.Gᶜ ∩ owners X).card := by
  have sumG : (∑ u ∈ P.G, Y u 2) = (P.G ∩ owners X).card := by
    have eq : (∑ u ∈ P.G, Y u 2) = ∑ u ∈ P.G, if X u = none then 1 else 0 := by
      refine Finset.sum_congr rfl fun u g => ?_
      rw [Q.exactG u g]
      by_cases c : X u = none <;> simp [D,scheme,post,c,cb,ab,BidFirst.labels.thd]
    have f : P.G.filter (fun u => X u = none) = P.G ∩ owners X := by ext; simp
    rw [eq,← Finset.sum_filter,f,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  have sumF : (∑ u ∈ P.Gᶜ, Y u 2) = (titles P Y).card := by
    have eq : (∑ u ∈ P.Gᶜ, Y u 2) = ∑ u ∈ P.Gᶜ, if 0 < Y u 2 then 1 else 0 := by
      refine Finset.sum_congr rfl fun u f => ?_
      rcases Q.active u (Finset.mem_compl.mp f) with a|⟨x,y,_,e⟩
      · change active h b z n (Y u) at a
        rcases a with ⟨y,_,_,e⟩|⟨y,_,_,e⟩|⟨y,_,e⟩ <;> simp [e,ab,BidFirst.labels.thd]
      simp [e,Excess.pair,BidFirst.labels.thd]
    rw [eq,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  change ∑ u, Y u 2 = P.s 2 at stock
  rw [← Finset.sum_add_sum_compl P.G,sumG,sumF] at stock
  have := partsC L.toEvent
  omega

theorem f_title (v : ι) (c : v ∈ titles P Y) : ∃ y ≤ k, Y v = cb y := by
  obtain ⟨f,pos⟩ := Finset.mem_filter.mp c
  have clean : Y v 0 = 0 := by
    have bound : P.Gᶜ.card*(P.Gᶜ.card+1) + (s + 1 + (P.Gᶜ ∩ owners X).card) ≤
        ∑ u ∈ P.Gᶜ, weight P (Y u) := by
      simpa only [Flow.Sum,D,scheme,add_assoc] using Q.count
    exact (weight_bound bound).2 v (Finset.mem_compl.mp f) pos.ne'
  rcases Q.active v (Finset.mem_compl.mp f) with a|⟨x,y,le,e⟩
  · change active h b z n (Y v) at a
    rcases a with ⟨y,_,_,e⟩|⟨y,_,_,e⟩|⟨y,_,e⟩ <;> simp [e,ab,BidFirst.labels.thd] at pos
  rw [e,Excess.pair,BidFirst.labels.fst] at clean
  subst x
  exact ⟨y,by omega,e⟩

end Launch
end EFX.Board.Selection.Last