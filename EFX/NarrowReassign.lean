import EFX.NarrowReassignCost

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z c y : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v o : ι}
variable {L : P.Ladder q t h X i j r a p d}
variable {Z : Finset ι} {k : ι → ℕ} {π : Equiv.Perm ι}

namespace Bare

/-- Return the exceptional position to the original bidder. Its current
occupant either accepts an ordinary position, or takes a C position freed
by a displaced ordinary bidder. All G assignments are unchanged. -/
theorem reassign (D : Bare L n R Z b z)
    (H : Frame P (row0 P q Z b n z) (active P Z) (wallet P q) (R-z))
    (lt : (∑ u,k u) < R-z)
    (S : State P (row0 P q Z b n z) (active P Z) (wallet P q) k π)
    (sameC : ∀ u ∈ Z, k u = c) (sameP : ∀ u ∈ plain P Z b, k u = y)
    (enough : c ≤ k b) (busy : π b ∈ plain P Z b) (old : π o = b) (free : o ∉ P.G)
    (bad : owns P (row0 P q Z b n z) k π o < P.K o + c*P.rho o)
    (all : ∀ u, u ≠ o → P.K u+c*P.rho u ≤ owns P (row0 P q Z b n z) k π u)
    (ordinary : ∀ u ∈ plain P Z b, P.K u+c*P.rho u ≤ q+1+(y : ℝ)*P.rho u)
    (small : ∀ u ∈ upper P Z, q+1+k u ≤ q+1-n+(z+k b))
    (group : ∀ u ∈ P.G, u ∈ Z ↔ π u ∈ Z) :
    Next P (row0 P q Z b n z) (active P Z) (wallet P q) k := by
  obtain ⟨v,ord,moved⟩ := D.displaced busy old free group
  obtain ⟨low,title,safe⟩ := D.return_guard sameC sameP enough small
    (D.return_cost S sameC sameP enough busy old ord moved)
  have bo : b ≠ o := fun e => (Finset.mem_erase.mp busy).1 ((congrArg π e).trans old)
  have vb : v ≠ b := (Finset.mem_erase.mp ord).1
  let σ := (Equiv.swap o v).trans ((Equiv.swap b o).trans π)
  have fix : σ b = b := by simp [σ,Equiv.swap_apply_def,bo,vb.symm,old]
  have recv : σ v = π b := by simp [σ]
  have keep (l : ι) (lb : l ≠ b) (lo : l ≠ o) (lv : l ≠ v) : σ l = π l := by
    simp [σ,Equiv.swap_apply_def,lb,lo,lv]
  have onG (l : ι) (g : l ∈ P.G) : σ l = π l :=
    keep l (fun e => D.outside (e ▸ g)) (fun e => free (e ▸ g))
      (fun e => (D.low_plain ord).1 (e ▸ g))
  have cap (l : ι) (lb : l ≠ b) :
      owns P (row0 P q Z b n z) k π l ≤ owns P (row0 P q Z b n z) k σ l ∧
      P.K l+c*P.rho l ≤ owns P (row0 P q Z b n z) k σ l := by
    by_cases lv : l = v
    · subst l
      have ok : P.K v+c*P.rho v ≤ owns P (row0 P q Z b n z) k σ v := by
        rw [owns,recv,p_price busy,sameP _ busy]
        exact ordinary v ord
      refine ⟨le_trans ?_ ok,ok⟩
      rcases moved with e|e
      · rw [e]; exact bad.le
      rw [owns,c_price e,sameC _ e]
    by_cases lo : l = o
    · subst l
      have e := moved.resolve_left (Ne.symm lv)
      have ov : σ o = π v := by simp [σ,Equiv.swap_apply_def,vb,Ne.symm lv]
      have now : owns P (row0 P q Z b n z) k σ o = P.K o+c*P.rho o := by
        rw [owns,ov,c_price e,sameC _ e]
      rw [now]
      exact ⟨bad.le,le_rfl⟩
    unfold owns
    rw [keep _ lb lo lv]
    exact ⟨le_rfl,all l lo⟩
  have T : State P (row0 P q Z b n z) (active P Z) (wallet P q) k σ := by
    constructor
    · intro l
      by_cases e : l = b
      · subst l; rw [fix]; exact low
      exact (S.floor l).trans (cap l e).1
    · intro l w
      by_cases e : l = b
      · subst l; rw [fix]; exact safe w
      exact (S.fair l w).mono (cap l e).1
    · intro l g
      rw [onG _ g]
      exact S.noA l g
    intro l ne
    have g : l ∈ P.G := by
      by_contra ng
      exact ne (by simp [active,ng])
    rw [onG _ g,S.fix l ne]
  apply T.ready H lt i
  · intro l
    rw [c_price D.col,sameC i D.col]
    by_cases e : l = b
    · subst l; rw [owns,fix]; exact title
    exact (cap l e).2
  simp [c_slot D.col,cb,BidFirst.labels.fst]

end Bare
end EFX.Board.Narrow
