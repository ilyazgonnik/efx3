import EFX.FlagDual
import EFX.FlagPrimary

/-! Selecting paid flags without losing the number of promoted ordinary rows.
At low demand we extend the upper set using a surcharge. A negative
ordinary price switches to the dual quota. At high demand this second
quota is available outright. -/
noncomputable section
namespace EFX.Quota
variable {ι : Type} [DecidableEq ι]
variable {N S U W C O : Finset ι} {R D : ι → ℝ} {T p y : ℝ} {z : ℕ}

variable [Fintype ι] [Nonempty ι]

theorem Flags.choose_flag (H : Flags N S U R D T) (cap : z < N.card) :
    FlagStrong N S U R D T z ∨ FlagDual N S U R D z := by
  rcases lt_or_ge (U.card + z) N.card with room|full
  · have l (i) (ig : i ∈ N) (iu : i ∉ U) (is' : i ∉ S) : D i ≤ 0 :=
      (H.low i (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ig,is'⟩,iu⟩)).1
    obtain ⟨y,W,C,hy,cw,top,cc,f⟩ := surcharge room.le rfl H.st
      (fun i h => (H.high i h).1.le) H.old_top (by omega) l
    obtain ⟨p,Q⟩ := price_exists top f hy (cw.trans_lt room)
    rcases le_or_gt y p with pay|neg
    · left
      rcases le_or_gt (p-y) T with afford|costly
      · exact ⟨W,C,p,y,Q,cw,cc,pay,H.primary_count Q cc afford,afford⟩
      · exact H.primary_expensive Q cw cc costly
    · have E := H.dual_entry Q cc neg
      rw [cw] at E
      exact Or.inr (H.finish_dual cap E.1 E.2)
  · have := H.old_count
    have := Finset.card_le_card H.ut
    exact Or.inr (H.finish_dual cap (by omega) (broad _ _ (by omega) (by omega)))

theorem flag_choice_strong (st : S ⊆ N) (ut : U ⊆ N \ S) (rt : ∀ i ∈ N, 0 < R i) (tt : 0 < T)
    (high : ∀ i ∈ S, 0 < D i ∧ R i - D i ≤ T)
    (low : ∀ i ∈ (N \ S) \ U, D i ≤ 0 ∧ R i ≤ T)
    (upp : ∀ i ∈ U, T < R i ∧ D i ≤ R i - T) (cap : z < N.card) :
    (∃ W C p y, Priced N R D W C p y ∧ W.card = U.card + z ∧ C.card = S.card ∧
      y ≤ p ∧ U.card ≤ (W \ C).card ∧ p-y ≤ T) ∨
    (∃ W O p y, Priced N R (fun i => R i - D i) W O p y ∧
      W.card + (N \ S).card = U.card + z ∧ O.card = (N \ S).card ∧ y ≤ p) :=
  Flags.choose_flag ⟨st,ut,rt,tt,high,low,upp⟩ cap

theorem flag_choice (st : S ⊆ N) (ut : U ⊆ N \ S) (rt : ∀ i ∈ N, 0 < R i) (tt : 0 < T)
    (high : ∀ i ∈ S, 0 < D i ∧ R i - D i ≤ T)
    (low : ∀ i ∈ (N \ S) \ U, D i ≤ 0 ∧ R i ≤ T)
    (upp : ∀ i ∈ U, T < R i ∧ D i ≤ R i - T) (cap : z < N.card) :
    (∃ W C p y, Priced N R D W C p y ∧ W.card = U.card + z ∧ C.card = S.card ∧
      y ≤ p ∧ U.card ≤ (W \ C).card) ∨
    (∃ W O p y, Priced N R (fun i => R i - D i) W O p y ∧
      W.card + (N \ S).card = U.card + z ∧ O.card = (N \ S).card ∧ y ≤ p) := by
  rcases flag_choice_strong st ut rt tt high low upp cap with
    ⟨W,C,p,y,Q,cw,cc,pay,count,_⟩|dual
  · exact Or.inl ⟨W,C,p,y,Q,cw,cc,pay,count⟩
  · exact Or.inr dual

end EFX.Quota
