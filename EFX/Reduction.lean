import EFX.Layers
import EFX.Seeds

namespace EFX
variable {ι : Type} [Fintype ι] {v : Values ι} {s : Bundle}

theorem bundle_le_supply (X : Allocation ι) (i : ι) (p : Good) :
    X i p ≤ supply X p := by
  exact Finset.single_le_sum (f := fun j => X j p)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem complete_le {X : Allocation ι} (hc : Complete s X) (i : ι) (p : Good) :
    X i p ≤ s p := by
  rw [← show supply X = s from hc]
  exact bundle_le_supply X i p

theorem change_absent {w : Values ι}
    (he : ∀ i p, 0 < s p → w i p = v i p) (hw : Solvable w s) :
    Solvable v s := by
  obtain ⟨X,hc,hf⟩ := hw
  have hv (i j : ι) : value (w i) (X j) = value (v i) (X j) := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : 0 < X j p
    · rw [he i p (lt_of_lt_of_le h (complete_le hc j p))]
    · simp [Nat.eq_zero_of_not_pos h]
  refine ⟨X,hc,(fair_iff _ _).mpr ?_⟩
  intro i j p hp
  have h := (fair_iff _ _).mp hf i j p hp
  rw [hv,hv,he i p (lt_of_lt_of_le hp (complete_le hc j p))] at h
  exact h

def OnPair (s : Bundle) (a b : Good) : Prop :=
  ∀ p, p ≠ a → p ≠ b → s p = 0

theorem pair_stock {a b : Good} (hne : a ≠ b) (h : OnPair s a b) :
    parcel (s a) a + parcel (s b) b = s := by
  funext p
  by_cases ha : p = a
  · subst p
    simp [parcel,Ne.symm hne]
  by_cases hb : p = b
  · subst p
    simp [parcel,hne]
  simp [parcel, Ne.symm ha, Ne.symm hb,h p ha hb]

variable [Nonempty ι]

theorem two_types (hv : Positive v) (a b : Good) (hab : a ≠ b)
    (hs : OnPair s a b) : Solvable v s := by
  classical
  let w : Values ι := fun i p => if p = b then v i b else v i a
  let t : ι → Good := fun i => if v i a ≤ v i b then b else a
  have hw : Positive w := by
    intro i p
    unfold w
    split <;> apply hv
  have ht : Favorite w t := by
    intro i p
    by_cases h : v i a ≤ v i b
    · by_cases e : p = b <;> simp [w,t,h,e]
    · have rev := (lt_of_not_ge h).le
      by_cases e : p = b <;> simp [w,t,h,e,hab,rev]
  apply change_absent (w := w)
  · intro i p hp
    by_cases e : p = b
    · simp [w,e]
    have he : p = a := by
      by_contra hn
      exact (Nat.ne_of_gt hp) (hs p hn e)
    simp [w,he,hab]
  refine reduce_layers (positive_nonnegative hw) ht (fun r => OnPair r a b) ?_ ?_ s hs
  · intro r hr _ p hpa hpb
    simp [hr p hpa hpb]
  · intro r hr he
    obtain ⟨c,hc⟩ := he
    by_cases ca : c = a
    · subst c
      have sol := two_scarce hw b a t ht (r a) (r b) hc.le
      rwa [pair_stock hab hr] at sol
    by_cases cb : c = b
    · subst c
      have sol := two_scarce hw a b t ht (r b) (r a) hc.le
      rwa [add_comm,pair_stock hab hr] at sol
    have hz : fans t c = 0 := by
      have hne : ∀ i, t i ≠ c := by
        intro i
        unfold t
        split
        · exact Ne.symm cb
        · exact Ne.symm ca
      simp [fans, supply, layer, single, hne]
    omega

theorem few_types (hv : Positive v) (hs : FewTypes s) : Solvable v s := by
  obtain ⟨p,hp⟩ := hs
  have h : ∀ q : Good, ∃ a b : Good, a ≠ b ∧ ∀ r : Good, r ≠ a → r ≠ b → r = q := by
    decide
  obtain ⟨a,b,hab,hc⟩ := h p
  apply two_types hv a b hab
  intro r ra rb
  rw [hc r ra rb,hp]

/-- Arbitrary stocks reduce to the strictly positive, scarce-favorite case. -/
theorem from_scarce (core : ScarceCase ι) : ThreeTypes ι := by
  intro v s hv
  obtain ⟨t,ht⟩ := favorite_exists v
  refine reduce_layers (positive_nonnegative hv) ht (fun _ => True)
    (fun _ _ _ => trivial) ?_ s trivial
  intro r _ he
  by_cases h : FewTypes r
  · exact few_types hv h
  obtain ⟨p,hp⟩ := he
  exact core v r hv (fun q => Nat.pos_of_ne_zero (fun e => h ⟨q,e⟩)) ⟨t,p,ht,hp⟩

theorem reduction_iff : ThreeTypes ι ↔ ScarceCase ι :=
  ⟨fun h v s hv _ _ => h v s hv, from_scarce⟩

end EFX
