import EFX.LongState
import EFX.LongAppend

/-! The finite source/whole-layer circulation, stopping before a partial layer. -/
noncomputable section
namespace EFX.Board.Selection.Flow
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {k n e z p x y w q : ℕ} {u v b : ι} {X Y : Allocation ι}


variable {D : Layout ι}

theorem State.title (L : Rules P D) (Q : State P D k n Y) (lt : n < D.fuel)
    (pay : Pay P k Y) (u : ι) :
    Safe P u (BidFirst.bill P u (Y u)) (cb k + single 1) := by
  have le : (k : ℝ) + 1 ≤ D.limit := by exact_mod_cast Q.toTime.next L lt
  by_cases g : u ∈ P.G
  · rw [Q.exactG u g]
    have p := L.floorG k n Q.toTime u g
    exact cb_append p.2 ((mul_le_mul_of_nonneg_right le (P.rho_pos u).le).trans p.1)
  apply cb_append (pay u g)
  have e := mul_le_mul_of_nonneg_left (rhoF g)
    (add_nonneg (Nat.cast_nonneg k (α:=ℝ)) zero_le_one)
  linarith only [e,le,L.floorF u g,Q.paid u g]

theorem State.plusF (L : Rules P D) (Q : State P D k n Y) (lt : n < D.fuel)
    (fail : ¬ Pay P k Y) (f : b ∉ P.G)
    (old : ∀ u ∉ P.G, BidFirst.bill P u (Y b) ≤ BidFirst.bill P u (Y u)) :
    State P D k (n+1) (addB Y {b}) := by
  have h : Both D k (n+1) (Y b + single 1) ∧
      ∀ u, Safe P u (BidFirst.bill P u (Y u)) (Y b + single 1) := by
    rcases Q.active b f with a|⟨x,y,_,e⟩
    · obtain ⟨p,s,guard⟩ := L.ordinary k n Q.toTime lt _ a
      refine ⟨Or.inl s,?_⟩
      intro u
      by_cases g : u ∈ P.G
      · rw [Q.exactG u g]; exact guard _ g
      exact source_step g p (old _ g)
    rw [e] at old ⊢
    have h : x+y < k := by
      unfold Pay at fail
      push_neg at fail
      obtain ⟨u,f,lo⟩ := fail
      exact pair_less f (old u f) lo
    refine ⟨Or.inr ⟨x,y+1,by omega,pair_step _ _⟩,?_⟩
    intro u
    have le := Q.toTime.next L lt
    by_cases g : u ∈ P.G
    · rw [Q.exactG u g]
      have p := L.floorG k n Q.toTime u g
      exact g_append g p.1 h (by omega) p.2
    exact f_append g ((L.floorF _ g).trans (Q.paid u g)) (by omega) (old _ g)
  have eq : ({b} : Finset ι).card = 1 := Finset.card_singleton _
  rw [← eq]
  refine Q.give L k (by omega) Q.low (Q.spent.trans (Nat.le_add_right _ _)) ?_ ?_ ?_
  · intro u v mem
    have e := Finset.mem_singleton.mp mem
    subst v
    exact Or.inl ((h.2 u).mono (step_bill _ _ _))
  · intro u g
    have ne : u ≠ b := fun e => f (e ▸ g)
    simp [addB,ne,Q.exactG _ g]
  intro u uf
  by_cases e : u = b
  · subst u
    simpa [addB] using h.1
  rw [eq,show addB Y {b} u = Y u by simp [addB,e]]
  exact (Q.active _ uf).imp_left (L.persist _ _ (Nat.le_succ _) _)

theorem State.plusG (L : Rules P D) (good : Proper P D) (Q : State P D k n Y)
    (cap : n + P.G.card ≤ D.fuel) (pay : Pay P k Y) :
    State P D (k+1) (n+P.G.card) (addB Y P.G) := by
  have pos := Finset.card_pos.mpr L.inner
  have lt : n < D.fuel := by omega
  have spent : (k+1-D.initial)*P.G.card ≤ n+P.G.card := by
    rw [show k+1-D.initial = (k-D.initial)+1 by have := Q.low; omega,Nat.succ_mul]
    exact Nat.add_le_add_right Q.spent _
  refine Q.give L (k+1) cap (by have := Q.low; omega) spent ?_ ?_ ?_
  · intro u v gv
    by_cases c : D.base k v = cb k
    · rw [Q.exactG _ gv,c]
      exact Or.inl ((Q.title L lt pay u).mono (step_bill _ _ _))
    by_cases gu : u ∈ P.G
    · have safe : Safe P u (BidFirst.bill P u (Y u)) (Y v) := by
        rcases Q.safe u v with e|⟨_,_,e⟩
        · exact e
        simpa [P.rho_in gu] using e
      have p : 0 < Y v 1 := by rw [Q.exactG _ gv]; exact (good k v gv).resolve_left c
      rw [show addB Y P.G u = Y u + single 1 by simp [addB,gu],plus_b]
      exact Or.inl (common _ p safe)
    rw [Q.exactG _ gv,← L.increment _ _ gv]
    exact (((L.upper k n Q.toTime cap _ gv).resolve_left c) u gu).mono
      ((Q.paid _ gu).trans (step_bill _ _ _))
  · intro u g
    simp [addB,g,Q.exactG _ g,L.increment _ _ g]
  intro u f
  rw [show addB Y P.G u = Y u by simp [addB,f]]
  rcases Q.active u f with p|⟨x,y,s,e⟩
  · exact Or.inl (L.persist _ _ (Nat.le_add_right _ _) _ p)
  exact Or.inr ⟨x,y,by omega,e⟩

theorem State.continue_run {k n : ℕ} {Y : Allocation ι} (L : Rules P D) (good : Proper P D) (Q : State P D k n Y) :
    ∃ k' n' Z, State P D k' n' Z ∧ supply Z = supply Y + parcel (n'-n) 1 ∧
      n ≤ n' ∧ Stop P D k' n' Z := by
  by_cases top : n = D.fuel
  · exact ⟨k,n,Y,Q,by simp,le_rfl,Or.inl top⟩
  have lt : n < D.fuel := lt_of_le_of_ne Q.cap top
  obtain ⟨W,H,eq,b,bf,src⟩ := Q.source L
  have step : ∃ k', ∃ S : Finset ι, S.Nonempty ∧ State P D k' (n+Finset.card S) (addB W S) ∨
      Stop P D k n W := by
    by_cases pay : Pay P k W
    · by_cases cap : n+P.G.card ≤ D.fuel
      · exact ⟨k+1,P.G,Or.inl ⟨L.inner,H.plusG L good cap pay⟩⟩
      exact ⟨k,P.G,Or.inr (Or.inr ⟨lt_of_not_ge cap,pay⟩)⟩
    exact ⟨k,{b},Or.inl ⟨Finset.singleton_nonempty _,by simpa using H.plusF L lt pay bf src⟩⟩
  obtain ⟨k',S,⟨p,go⟩|stop⟩ := step
  · obtain ⟨k'',n',Z,hZ,h,le,s⟩ := State.continue_run L good go
    refine ⟨k'',n',Z,hZ,?_,by omega,s⟩
    rw [h,step_stock,eq,add_assoc]
    congr 1
    funext z
    by_cases e : (1 : Good) = z <;> simp [parcel,e] <;> omega
  exact ⟨k,n,W,H,by simp [eq],le_rfl,stop⟩
termination_by D.fuel-n
decreasing_by have := Finset.card_pos.mpr p; have := go.cap; omega

theorem run (L : Rules P D) (good : Proper P D) (Q : State P D D.initial 0 Y) :
    ∃ k n Z, State P D k n Z ∧ supply Z = supply Y + parcel n 1 ∧ Stop P D k n Z := by
  obtain ⟨k,n,Z,t,h,_,s⟩ := Q.continue_run L good
  exact ⟨k,n,Z,t,by simpa using h,s⟩

end EFX.Board.Selection.Flow

