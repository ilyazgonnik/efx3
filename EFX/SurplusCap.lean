import EFX.Threshold

/-!
An asymmetric extension of the two-good cardinality cap.
If fewer than d−z complete layers of A are available, the B stock
may exceed d per B fan by z copies. All bundles still have size at most d.
-/
namespace EFX
open Dense
variable {ι : Type} [Fintype ι] {v : Values ι} {s : Bundle}
section
variable [Nonempty ι]

theorem spare_witness {a c : Good} {d : ℕ} (hv : Positive v) 
    (hac : a ≠ c) (hs : OnPair s a c)
    (t : ι → Good) (ht : Favorite v t) (hpair : ∀ i, t i = a ∨ t i = c)
    (hka : s a < d * (fans t a + 1)) (hkc : s c < fans t c) :
    Capped v s d := by
  classical
  obtain ⟨S,u,hsCard,hu,hin,hout⟩ := selectFans hv a c t ht (s c) hkc.le
  have H := seed_prices hv S a c u hu hin hout
  obtain ⟨X,Q,hX,hf,_,hfix⟩ := H.fill (positive_nonnegative hv)
    (seed_fair (positive_nonnegative hv) S c) (s a)
  rw [seed_supply,hsCard,add_comm,pair_stock hac hs] at hX
  have hbin (j : ι) : X j c ≤ 1 := by
    rw [hfix j c (Ne.symm hac)]
    by_cases hj : j ∈ S <;> simp [seed,hj,single]
  let R := Finset.univ \ S
  have hcard : fans t a < R.card := by
    have h1 := fans_split t hac hpair
    have h2 : R.card + S.card = Fintype.card ι := by
      simpa [R] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    omega
  have witness : ∃ i ∈ R, X i a < d := by
    by_contra hn
    have hlow (i : ι) (hi : i ∈ R) : d ≤ X i a :=
      Nat.le_of_not_lt (fun h => hn ⟨i,hi,h⟩)
    have hupper : (∑ i ∈ R, X i a) ≤ s a := by
      rw [← hX]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
        (fun _ _ _ => Nat.zero_le _)
    have hm : d * R.card ≤ s a := by
      have := (Finset.sum_le_sum hlow).trans hupper
      simpa [Nat.mul_comm] using this
    exact (not_le.mpr hka) ((Nat.mul_le_mul_left d hcard).trans hm)
  obtain ⟨i,hi,hi'⟩ := witness
  have hz : X i c = 0 := by
    rw [hfix i c (Ne.symm hac)]
    simp [seed,(Finset.mem_sdiff.mp hi).2]
  exact ⟨X,hX,hf,capped_by_witness hv hac (supported hs hX) hbin hf i hz hi'⟩

theorem surplus_cap {a b : Good} {d z : ℕ}
    (hv : Positive v) (hab : a ≠ b) (hs : OnPair s a b)
    (t : ι → Good) (ht : Favorite v t) (hpair : ∀ i, t i = a ∨ t i = b)
    (ha : s a + z * fans t a < d * fans t a) (hb : s b ≤ d * fans t b + z) :
    Capped v s d := by
  induction d generalizing s with
  | zero => simp at ha
  | succ d ih =>
    have ha0 : s a ≤ (d+1) * fans t a := by omega
    have lt : z < d+1 := by
      by_contra! le
      have := Nat.mul_le_mul_right (fans t a) le
      omega
    by_cases hb' : s b < fans t b
    · exact scarce_capped hv (Nat.succ_pos _) hab hs t ht hpair ha0 hb'
    by_cases ha' : s a < fans t a
    · apply spare_witness hv (Ne.symm hab) (fun p h k => hs p k h) t ht
        (fun i => (hpair i).symm) _ ha'
      rw [Nat.mul_succ]
      omega
    have hle : fans t ≤ s := by
      intro p
      by_cases h : p = a
      · simpa [h] using Nat.le_of_not_lt ha'
      by_cases h' : p = b
      · simpa [h'] using Nat.le_of_not_lt hb'
      have hn (i : ι) : t i ≠ p := by
        rcases hpair i with e|e <;> simp [e,Ne.symm h,Ne.symm h']
      simp [fans,supply,layer,single,hn]
    rw [Nat.succ_mul] at ha hb
    obtain ⟨X,hX,hf,hm⟩ := ih (onPair_sub hs (fans t))
      (by simp only [Pi.sub_apply]; omega) (by simp only [Pi.sub_apply]; omega)
    refine ⟨X + layer t, ?_, restore (positive_nonnegative hv) ht hf, ?_⟩
    · unfold Complete at *
      rw [supply_add,hX]
      funext p
      exact Nat.sub_add_cancel (hle p)
    · intro i
      rw [Pi.add_apply,size_add,layer,size_single]
      exact Nat.succ_le_succ (hm i)

end

variable {a b c : Good}
theorem surplus_three {z : ℕ} (hv : Positive v)
    (O : ι → Prop) [DecidablePred O] [Nonempty (Subtype O)]
    (d : ℕ) (hab : a ≠ b)
    (t : Subtype O → Good) (hpair : ∀ i, t i = a ∨ t i = b)
    (hta : ∀ i : Subtype O, v i.val a ≤ v i.val (t i))
    (htb : ∀ i : Subtype O, v i.val b ≤ v i.val (t i))
    (na nb : ℕ)
    (sa : na + z * fans t a < (d+1) * fans t a)
    (sb : nb ≤ (d+1) * fans t b + z)
    (ha : ∀ i, ¬ O i → (d : ℝ) * v i a ≤ v i c)
    (hb : ∀ i, ¬ O i → (d : ℝ) * v i b ≤ v i c) :
    Solvable v (parcel na a + parcel nb b + parcel (Fintype.card {i // ¬ O i}) c) := by
  let s := parcel na a + parcel nb b
  have hs : OnPair s a b := by
    intro p hpa hpb
    simp [s,parcel,Ne.symm hpa,Ne.symm hpb]
  have hsa : s a = na := by simp [s,parcel,Ne.symm hab]
  have hsb : s b = nb := by simp [s,parcel,hab]
  let w : Values (Subtype O) := fun i p => if p = b then v i.val b else v i.val a
  have hw : Positive w := by
    intro i p
    unfold w
    split <;> apply hv
  have ht : Favorite w t := by
    intro i p
    have he : w i (t i) = v i.val (t i) := by
      rcases hpair i with ht'|ht' <;> simp [w,ht',hab]
    rw [he]
    unfold w
    split
    · apply htb
    · apply hta
  have hc := surplus_cap (z := z) hw hab hs t ht hpair (d := d+1)
      (by rw [hsa]; exact sa) (by rw [hsb]; exact sb)
  refine attach_singletons hv O d hab hs ?_ ha hb
  obtain ⟨X,hX,hf,hbound⟩ := hc
  have he (i : Subtype O) (p : Good) (hp : 0 < s p) : w i p = v i.val p := by
    by_cases e : p = b
    · simp [w,e]
    have he : p = a := by
      by_contra hn
      exact (Nat.ne_of_gt hp) (hs p hn e)
    simp [w,he,hab]
  have hu (i j : Subtype O) : value (w i) (X j) = value (v i.val) (X j) := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : 0 < X j p
    · rw [he i p (lt_of_lt_of_le h (complete_le hX j p))]
    · simp [Nat.eq_zero_of_not_pos h]
  refine ⟨X,hX,(fair_iff _ _).mpr ?_,hbound⟩
  intro i j p hp
  have H := (fair_iff _ _).mp hf i j p hp
  rw [hu,hu,he i p (lt_of_lt_of_le hp (complete_le hX j p))] at H
  exact H

variable [DecidableEq ι] {G Z : Finset ι} {d : ℕ}

theorem surplus_groups {z : ℕ} (n : Names a b c) (hv : Positive v)
    (hG : ∀ i ∈ G, v i a ≤ v i b) (hF : ∀ i ∉ G, v i b ≤ v i a)
    (hk : Z.card = s c) (hsmall : Z.card < Fintype.card ι)
    (winner : ∀ i ∈ Z, (d : ℝ) * big v a b i ≤ v i c)
    (ha : s a + z * (Gᶜ \ Z).card < (d+1) * (Gᶜ \ Z).card)
    (hb : s b ≤ (d+1) * (G \ Z).card + z) : Solvable v s := by
  haveI : Nonempty {i // i ∉ Z} := by
    have hh : ¬ (Finset.univ : Finset ι) ⊆ Z := by
      intro h
      have ht := Finset.card_le_card h
      rw [Finset.card_univ] at ht
      omega
    obtain ⟨i,_,hi⟩ := Finset.not_subset.mp hh
    exact ⟨⟨i,hi⟩⟩
  let t : {i // i ∉ Z} → Good := fun i => if i.val ∈ G then b else a
  have fa : fans t a = (Gᶜ \ Z).card := by
    apply count_outside
    intro i
    by_cases hi : i.val ∈ G <;> simp [t,hi,n.ab.symm]
  have fb : fans t b = (G \ Z).card := by
    apply count_outside
    intro i
    by_cases hi : i.val ∈ G <;> simp [t,hi,n.ab]
  have h : Solvable v (parcel (s a) a + parcel (s b) b +
      parcel (Fintype.card {i // ¬ i ∉ Z}) c) := by
    refine surplus_three (z := z) hv (fun i => i ∉ Z) d n.ab t ?_ ?_ ?_ _ _ ?_ ?_ ?_ ?_
    · intro i
      unfold t
      split <;> simp
    · intro i
      unfold t
      split
      · apply hG; assumption
      · exact le_rfl
    · intro i
      unfold t
      split
      · exact le_rfl
      · apply hF; assumption
    · rwa [fa]
    · rwa [fb]
    · intro i hi
      have hm : v i a ≤ big v a b i := le_max_left _ _
      exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d)).trans
        (winner i (not_not.mp hi))
    · intro i hi
      have hm : v i b ≤ big v a b i := le_max_right _ _
      exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d)).trans
        (winner i (not_not.mp hi))
  rw [card_double_neg,hk] at h
  change Solvable v (triple a b c (s a) (s b) (s c)) at h
  rwa [n.repr s] at h

end EFX
