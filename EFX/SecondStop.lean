import EFX.SecondBegin
import EFX.SecondRun

/-! Before adding B to C, either terminate or obtain a stopped placement
with enough unused B for all C titles and more. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

variable {L : Frame P q t h X i j r a l w b m} {A V C : Finset ι} {Y W : Allocation ι}
variable {M c s N k : ℕ} {e : ι}

theorem Route.capacity (R : Route L A z m (P.Gᶜ ∩ owners X).card n Y)
    (I : Receipt L A z n Y) (sel : Selected P q t h X a b e z) (depth : b < z)
    (cap : z+m+n ≤ w) (few : w ≤ z+m+n+P.s 2) : Solvable P.v P.s := by
  have more := L.S.more
  let N := w-(z+m)
  have en : N+z+1 ≤ w := by unfold N; omega
  have kn : n ≤ N := by unfold N; omega
  have kn' : N ≤ n + P.s 2 := by unfold N; omega
  obtain ⟨d,V,C,H,cv,cc⟩ := R.roles
  have pol := policy L sel depth (show A.Nonempty from ⟨d,H.marked⟩) R.side en
  have covers (u : ι) : Y u 2 ≤ bare (Y u) := by
    by_cases g : u ∈ P.G
    · rw [I.fixedG _ g,kept]
      split
      · simp [cb,bare,labels.thd]
      simp [ab,labels.thd]
    by_cases inA : u ∈ A
    · rcases H.cover _ inA with eq|lo|ti
      · obtain ⟨_,_,_,e⟩ := H.donor
        rw [eq,e]
        simp [ab,labels.thd]
      · obtain ⟨_,_,_,e⟩ := H.low _ lo
        rw [e]; simp [ab,labels.thd]
      rw [H.title _ ti]
      simp [cb,bare,labels.thd]
    rw [(I.fixedF _ g inA).1]
    simp [ab,labels.thd]
  have Q : Queue P l A (shape L z) (guardFloor L A) N n Y := by
    refine ⟨R.paid,R.safe,?_,?_⟩
    · intro u h
      rcases H.cover _ h with eq|lo|ti
      · obtain ⟨y,_,bd,e⟩ := H.donor
        exact Or.inl (Or.inl ⟨y,bd,eq ▸ e⟩)
      · obtain ⟨y,_,bd,e⟩ := H.low _ lo
        exact Or.inl (Or.inr ⟨y,bd,e⟩)
      exact Or.inr ⟨0,H.title _ ti⟩
    have le : P.s 2 ≤ remaining Y := by
      rw [← I.Ccount]
      exact Finset.sum_le_sum (fun x _ => covers x)
    omega
  have steps (x : ℕ) (le : n+x ≤ N) :
      ∃ W, Queue P l A (shape L z) (guardFloor L A) N (n+x) W ∧
        supply W = supply Y + parcel x 1 := by
    induction x with
    | zero => exact ⟨Y,Q,by simp⟩
    | succ x ih =>
      obtain ⟨W,q,s⟩ := ih (by omega)
      obtain ⟨Z,c,e⟩ := q.advance pol (by omega)
      exact ⟨Z,c,by rw [e,s,parcel_succ,add_assoc]⟩
  obtain ⟨W,q,s⟩ := steps (N-n) (by omega)
  apply close (l := l) _ _ _ q.safe
  · simpa [s,parcel] using I.Acount
  · rw [s,L.toEvent.book.stock,L.S.stock]
    simp [I.Bcount,parcel]
    unfold N; omega
  · simp [s,parcel,I.Ccount]

theorem Frame.stop (L : Frame P q t h X i j r a l w b m)
    (sel : Selected P q t h X a b e z) (depth : b < z)
    (left : z+m+P.s 2 < w) (no : ¬ Solvable P.v P.s) :
    ∃ Y d V C, Stopped L z Y d V C := by
  obtain ⟨A,Y,R,I⟩ := L.begin sel
  have mpos := L.S.more
  obtain ⟨W,k,bd,T,s,off,last⟩ := R.run sel depth (w-(z+m)) (by omega)
  rw [zero_add] at T
  have J := I.move R.side off s
  rw [zero_add] at J
  have more : z+m+k+P.s 2 < w := lt_of_not_ge
    (fun cap => no (T.capacity J sel depth (by omega) cap))
  have pay := (last.resolve_left (by omega)).2
  obtain ⟨d,V,C,H,cv,cc⟩ := T.roles
  refine ⟨W,d,V,C,T.side _ H.marked,
    fun v e => Finset.mem_compl.mpr (T.side _ (H.lows e)),
    fun v e => Finset.mem_compl.mpr (T.side _ (H.titles e)),H.omitV,H.omitC,H.disjoint,
    cv,cc,?_,?_,H.title,?_,?_,?_,J.usedA,by rwa [J.usedB]⟩
  · obtain ⟨y,le,cap,eq⟩ := H.donor
    exact ⟨y,le,by omega,eq⟩
  · intro v a
    obtain ⟨y,le,cap,eq⟩ := H.low _ a
    exact ⟨y,le,by omega,eq⟩
  · intro v f nd nv nc
    exact J.fixedF v f (fun m => (H.cover _ m).elim nd (fun e => e.elim nv nc))
  · intro u ng
    have lo := (higher L A u).trans (T.paid u)
    rw [Frame.low,if_neg ng] at lo
    exact max_le lo (pay u)
  intro u _ v f
  exact (T.safe u v).resolve_right (fun g => f g.1)

end EFX.Board.BidFirst.Shifted
