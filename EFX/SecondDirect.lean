import EFX.SecondDirectBase
import EFX.SecondStop

/-! A direct closing step with one extra B per title, and then one
per selected bare upper G role. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

variable {L : Frame P q t h X i j r a l w b m} {A V C : Finset ι} {Y W : Allocation ι}
variable {M c s N k : ℕ} {e : ι}

namespace Stopped
variable (H : Stopped L z Y d V C)
include H

theorem bank :
    supply (returnTo P q t h X a Y) 0 + l*P.Gᶜ.card = P.s 0 ∧
    supply (returnTo P q t h X a Y) 1 = Jump.B P.G q X + (∑ k ∈ P.Gᶜ, Y k 1) ∧
    supply (returnTo P q t h X a Y) 2 = P.s 2 := by
  let W := returnTo P q t h X a Y
  have sum (p : Good) : supply W p = (∑ k ∈ P.G, kept P q t h X a k p) + (∑ k ∈ P.Gᶜ, Y k p) := by
    rw [← sumAB P _ p]; congr 1
    · exact Finset.sum_congr rfl (fun i g => by simp [W,returnTo,g])
    exact Finset.sum_congr rfl (fun i g => by simp [W,returnTo,Finset.mem_compl.mp g])
  change supply W 0 + l*P.Gᶜ.card = _ ∧ supply W 1 = _ ∧ supply W 2 = _
  rw [sum,sum,sum]
  refine ⟨?_,?_,?_⟩
  · have co : (∑ k ∈ P.G, kept P q t h X a k 0) = ∑ k, height P q t h X a k := by
      refine (Finset.sum_congr rfl (g := fun u => height P q t h X a u) ?_).trans ?_
      · intro u g; rw [kept]; split
        next e => simp [cb,labels.fst,height,e]
        simp [ab,labels.fst]
      exact Finset.sum_subset (Finset.subset_univ _) (by intro u _ f; simp [height,f])
    rw [co,add_comm _ (∑ k ∈ P.Gᶜ, Y k 0)]
    exact H.budget
  · congr 1
    refine (Finset.sum_congr rfl (g := fun u => bcount P q X u) ?_).trans ?_
    · intro u g; rw [kept]; split
      next e => simp [cb,labels.snd,bcount,Jump.b,e]
      simp [ab,labels.snd]
    exact Finset.sum_subset (Finset.subset_univ _) (by intro u _ f; simp [bcount,Jump.b,f])
  · have cg : (∑ k ∈ P.G, kept P q t h X a k 2) = (P.G ∩ owners X).card := by
      have eq (u : ι) : kept P q t h X a u 2 = flag (owners X) u := by
        by_cases e : X u = none <;> simp [kept,cb,ab,labels.thd,flag,e]
      simp only [eq,flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]; congr 1
    have cf : (∑ k ∈ P.Gᶜ, Y k 2) = C.card := by
      rw [← sum_flag C]
      refine (Finset.sum_congr rfl (g := fun u => flag C u) ?_).trans ?_
      · intro v f
        by_cases c : v ∈ C
        · simp [H.title _ c,flag,c,cb,labels.thd]
        by_cases e : v = d
        · obtain ⟨_,_,_,eq⟩ := H.donor
          subst v
          simp [eq,ab,labels.thd,flag,c]
        by_cases lo : v ∈ V
        · obtain ⟨_,_,_,eq⟩ := H.low _ lo
          simp [eq,ab,labels.thd,flag,c]
        simp [(H.other _ (Finset.mem_compl.mp f) e lo c).1,ab,labels.thd,flag,c]
      exact Finset.sum_subset (Finset.subset_univ _) (fun _ _ f => if_neg (fun x => f (H.titles x)))
    rw [cg,cf,H.copies,splitC L.toEvent]

theorem ordinary_g (u : ι) :
    L.low u ≤ bill P u (returnTo P q t h X a Y u) ∧
    P.K u ≤ bill P u (returnTo P q t h X a Y u) := by
  rw [Frame.low,returnTo]
  by_cases g : u ∈ P.G
  · rw [if_pos g,if_pos g]
    have le : h + net P q t h X a u ≤ bill P u (kept P q t h X a u) := by
      rw [kept]; split
      next c => rw [cb_bill,netTitle L.toEvent a c]; simp
      next nc => rw [ab_bill]; exact height_own L.toEvent _ g nc
    exact ⟨le,(L.first_support.title _).trans le⟩
  rw [if_neg g,if_neg g]
  exact max_le_iff.mp (H.paid _ g)

theorem bank_safe (sel : Selected P q t h X a b e z) (depth : b < z) (u v : ι) :
    Covered P l u v (bill P u (returnTo P q t h X a Y u)) (returnTo P q t h X a Y v) := by
  by_cases gv : v ∈ P.G
  · rw [show returnTo P q t h X a Y v = kept P q t h X a v by simp [returnTo,gv]]
    apply Covered.mono _ (H.ordinary_g u).1
    rw [kept]; split
    · exact Or.inl (weak_title L _)
    next nc => exact lower_ordinary L _ gv nc
  rw [show returnTo P q t h X a Y v = Y v by simp [returnTo,gv]]
  left
  by_cases gu : u ∈ P.G
  swap
  · rw [returnTo,if_neg gu]; exact H.safe _ gu _ gv
  apply Safe.mono _ (H.ordinary_g u).1
  by_cases c : v ∈ C
  · rw [H.title _ c]; exact weak_title L _
  rw [Frame.low,if_pos gu]
  rw [← show guardFloor L ∅ u = h + net P q t h X a u by simp [guardFloor,gu]]
  by_cases eq : v = d
  · subst v
    obtain ⟨_,_,cap,eq⟩ := H.donor
    rw [eq]; exact donor_cap L (by simp) cap
  by_cases lo : v ∈ V
  · obtain ⟨_,_,cap,eq⟩ := H.low _ lo
    rw [eq]; exact normal_cap L sel depth (by simp) cap
  rw [(H.other _ gv eq lo c).1,guardFloor,if_pos gu]
  apply a_safe
  rw [Nat.cast_succ]
  linarith only [L.floor,L.net_nn u]

end Stopped

theorem Frame.direct (L : Frame P q t h X i j r a l w b m) (high : h ≤ (q:ℝ)+t)
    (ready : ∀ u ∈ P.G, X u = some false → P.R u ≤ (⌈h+a-q⌉₊ : ℝ))
    (cap : w ≤ b+1+m+P.s 2+(uppers X).card) : Solvable P.v P.s := by
  by_contra no
  obtain ⟨z,e,_,depth,sel,_,left⟩ := L.after no
  obtain ⟨Y,d,V,C,H⟩ := L.stop sel depth left no
  have extra := H.extra
  have used := H.used
  have fit : w-((∑ k ∈ P.Gᶜ, Y k 1) + P.s 2) ≤ (uppers X).card := by omega
  obtain ⟨U,_,sub,c⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) fit
  let D := grants P X C ∪ U
  let W := returnTo P q t h X a Y
  have count : D.card = P.s 2 + U.card := by
    unfold D
    rw [Finset.card_union_of_disjoint (H.disjoint_upper.mono_right sub),H.totalC]
  apply no
  obtain ⟨A,B,Cs⟩ := H.bank
  apply close (Y:=serveLow W D) (l:=l)
  · rw [serve_count]; simpa [parcel,W] using A
  · rw [serve_count,L.toEvent.book.stock,L.S.stock]
    simp [W,B,parcel,count]
    omega
  · rw [serve_count]; simp [W,Cs,parcel]
  intro u v
  have inc : bill P u (W u) ≤ bill P u (serveLow W D u) := by
    by_cases m : u ∈ D
    · rw [serve_yes _ m,plus_b]; exact le_add_of_nonneg_right (P.rho_pos _).le
    rw [serve_no _ m]
  by_cases gv : v ∈ D
  swap
  · rw [serve_no _ gv]; exact (H.bank_safe sel depth _ _).mono inc
  rw [serve_yes _ gv]
  left
  rcases Finset.mem_union.mp gv with c|e
  · rw [show W v = cb 0 from H.is_title c,cb_step]
    exact cb_safe le_rfl ((H.ordinary_g u).2.trans inc)
      ((L.lower_floor_one u).trans ((H.ordinary_g u).1.trans inc))
  have tag := sub e
  have g := (Finset.mem_sdiff.mp (L.toEvent.book.hit.extra tag)).1
  have p := (mem_uppers _ _).mp tag
  have eq : W v = ab 0 (q+1) := by
    simp [W,returnTo,kept,p,g,height,rate,bcount,Jump.b,Nat.ceil_eq_zero.mpr (sub_nonpos.mpr high)]
  rw [eq,ab_step]
  apply ab_safe (by simp)
  have le := H.payment depth ready D Finset.subset_union_left u
  change ((q : ℝ)+1)*P.rho u ≤ bill P u (serveLow W D u) at le
  push_cast
  linarith only [le]

end EFX.Board.BidFirst.Shifted
