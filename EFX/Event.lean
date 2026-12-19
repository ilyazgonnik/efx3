import EFX.Ranking

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)

/-- The actual numerical jump data. No conclusion about existence of
a complete allocation occurs among the hypotheses of this certificate. -/
structure Event (q : ℕ) (t h : ℝ) (W : ι → Jump.Pick) (i j : ι) (r : ℕ) : Prop where
  layer : q ≤ P.d
  premium : 1 ≤ t
  floor : (P.d : ℝ) ≤ h
  choice : ∀ l, P.allowed q t h l (W l)
  copies : Jump.C W = P.s 2
  winner : W i = none
  ordinary : W j = some false
  inside : i ∈ P.G
  outside : j ∉ P.G
  strict : t < P.R i
  marginal : P.K i = ((q : ℝ)+1)*P.R i + h - q - t
  tie : P.K j = h
  pos : 0 < r
  bound : r ≤ q
  stock : P.s 1 = q * (P.G \ owners W).card + (uppers W).card + r

def hasEvent (q : ℕ) (t : ℝ) := ∃ h W i j r, P.Event q t h W i j r

variable {P} {q : ℕ} {t : ℝ} {X Y : ι → Jump.Pick}

theorem cross [Nonempty ι] (bad : ¬ Solvable P.v P.s)
    (layer : q ≤ P.d) (prem : 1 ≤ t)
    (left : P.ranked q t X) (below : Jump.B P.G q X < P.s 1)
    (quota : Jump.C Y = P.s 2) (right : P.quoted q t Y)
    (above : P.s 1 < Jump.B P.G q Y) : P.hasEvent q t := by
  obtain ⟨cx,prio,l,xl,hd,ox⟩ := left
  obtain ⟨m,ym,_,oy⟩ := right
  have eq := le_antisymm (P.price_le cx quota xl ym ox oy) (P.price_le quota cx ym xl oy ox)
  rw [← eq] at oy
  let h := P.score q t l
  let menu : ι → Jump.Pick → Prop :=
    fun i z => P.allowed q t h i z ∧ (z = X i ∨ z = Y i)
  have skip (W : ι → Jump.Pick) (ok : ∀ i, menu i (W i)) (c : Jump.C W = P.s 2) :
      Jump.B P.G q W ≠ P.s 1 := fun e =>
    bad (solves layer hd (fun i => (ok i).1) c e)
  obtain ⟨W,i,j,ok,cw,wi,wj,ig,jg,yi,yj,lo,hi,cap⟩ :=
    Jump.straddle menu P.G q (P.s 2) (P.s 1) Y (fun i => ⟨oy i,Or.inr rfl⟩)
      quota above skip X (fun i => ⟨ox i,Or.inl rfl⟩) cx below
  have xi : X i = none := by
    rcases (ok i).2 with e|e
    · exact e.symm.trans wi
    · exact (yi (e.symm.trans wi)).elim
  have xj : X j ≠ none := by
    rcases (ok j).2 with e|e
    · exact fun f => wj (e.trans f)
    · exact (wj (e.trans yj)).elim
  have wi' := (ok i).1
  have yj' := oy j
  rw [wi,allowed] at wi'
  rw [yj,allowed] at yj'
  have si : P.score q t i = h := le_antisymm (P.score_loser (oy i) yi) wi'
  have sj : P.K j = h := (P.score_out (q := q) jg prem).symm.trans
    (le_antisymm (P.score_loser (ok j).1 wj) yj')
  have strict : t < P.R i := by
    by_contra! he
    have p := prio i xi ig j xj jg
    rw [sj,← P.base_active i he,si] at p
    exact lt_irrefl h p
  have detail : W j = some false := by
    cases e : W j with
    | none => exact (wj e).elim
    | some z =>
      cases z with
      | false => rfl
      | true =>
        have a := (ok j).1
        rw [e,allowed] at a
        exact (jg a.2.2).elim
  refine ⟨h,W,i,j,P.s 1 - Jump.B P.G q W,layer,prem,hd,fun x => (ok x).1,
    cw,wi,detail,ig,jg,strict,?_,sj,by omega,by omega,?_⟩
  · rw [P.upper_active i strict.le] at si
    unfold baseScore at si
    linarith
  · rw [← b_count (P := P) (q := q) (t := t) (h := h) (X := W) (fun i => (ok i).1)]
    omega

end EFX.Board
