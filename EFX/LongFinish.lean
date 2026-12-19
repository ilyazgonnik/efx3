import EFX.LongFree
import EFX.LongGraph

/-! Finish the many-C crossing by using zero-A positions in order order. -/
noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Y : Allocation ι} {A B : ι → ℕ}


namespace LongOffer
open Flow
variable (O : LongOffer P q t h X a w n A B Y)
variable (M : Mode P q t h X i j r a)
variable {p z : ℕ} {V : Allocation ι} {S : Finset ι}

include O M

theorem partial_step (H : State P O.scheme k p V) (lt : p < n) (pay : Pay P k V)
    (cap : n-p ≤ P.G.card) :
    ∃ W, supply W = supply V + parcel (n-p) 1 ∧
      ∀ u v, Safe P u (BidFirst.bill P u (W u)) (W v) := by
  obtain ⟨S,sub,sz,order⟩ := O.free_set H cap
  refine ⟨addB V S,by rw [step_stock,sz],?_⟩
  intro u v
  by_cases s : v ∈ S
  swap
  · rw [show addB V S v = V v by simp [addB,s]]
    have same : Safe P u (BidFirst.bill P u (V u)) (V v) := by
      rcases H.safe u v with ok|⟨_,_,ok⟩
      · exact ok
      simpa [scheme] using ok
    exact same.mono (step_bill _ _ _)
  rw [show addB V S v = V v + single 1 by simp [addB,s]]
  have free : V v 0 = 0 := (Finset.mem_filter.mp (sub s)).2
  by_cases g : v ∈ P.G
  · by_cases c : X v = none
    · rw [O.gslot_eq H g,Excess.gslot,if_pos c]
      exact (O.shorter M H lt pay le_rfl u).mono (step_bill _ _ _)
    have all : P.G ∩ owners X ⊆ S :=
      order.resolve_left (fun inc => c ((mem_owners X v).mp (Finset.mem_inter.mp (inc s)).2))
    have e : A v = 0 := by simpa [O.gslot_eq H g,Excess.gslot,c,ab,BidFirst.labels.fst] using free
    exact O.upper_paid M H lt g c e all u
  have wlt : w < q := by
    have := O.size
    have := Finset.card_pos.mpr (show P.G.Nonempty from ⟨i,M.inside⟩)
    omega
  obtain ⟨z,le,eq⟩ := O.slotF M H g free wlt (ceilQ M.toEvent)
  rw [eq]
  exact (O.shorter M H lt pay le u).mono (step_bill _ _ _)

theorem finish :
    ∃ W, supply W = supply Y + parcel n 1 ∧
      ∀ u v, Safe P u (BidFirst.bill P u (W u)) (W v) := by
  obtain ⟨k,p,V,H,eq,stop⟩ := Flow.run (O.policy M) O.proper O.launch
  have cap : p ≤ n := H.cap
  by_cases e : p = n
  · subst p
    refine ⟨V,eq,?_⟩
    intro u v
    rcases H.safe u v with ok|⟨_,_,ok⟩
    · exact ok
    simpa [scheme] using ok
  have last : p+P.G.card > n ∧ Pay P k V := stop.resolve_left e
  obtain ⟨W,w,safe⟩ := O.partial_step M H (by omega) last.2 (by omega)
  refine ⟨W,?_,safe⟩
  rw [w,eq,add_assoc]
  congr 1
  funext u
  by_cases e : (1 : Good) = u <;> simp [parcel,e] <;> omega

theorem solve (ac : supply Y 0 + l*P.Gᶜ.card = P.s 0)
    (bc : supply Y 1 + n + l*P.G.card = P.s 1)
    (cc : supply Y 2 = P.s 2) : Solvable P.v P.s := by
  obtain ⟨W,eq,safe⟩ := O.finish M
  apply close (Y := W) (l := l) _ _ _ safe
  · simp [eq,parcel,ac]
  · simp [eq,parcel,bc]
  simp [eq,parcel,cc]

end LongOffer
end EFX.Board.Selection.Excess

