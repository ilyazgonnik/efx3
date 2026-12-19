import EFX.Cap

namespace EFX
variable {ι : Type} {v : Values ι} {s : Bundle} {a b c : Good}

/-- A portfolio with d + 1 items leaves at most d after a deletion. -/
theorem pay_by_count (w : Row) (d : ℕ) (hab : a ≠ b)
    (hs : OnPair s a b) (hsize : size s ≤ d + 1)
    (ha : (d : ℝ) * w a ≤ w c) (hb : (d : ℝ) * w b ≤ w c)
    (hpos : ∀ p, 0 ≤ w p) (p : Good) (hp : 0 < s p) :
    value w (erase s p) ≤ w c := by
  have h1 := congrArg size (erased_plus s p hp)
  rw [size_add,size_single] at h1
  have hr : OnPair (erase s p) a b := onPair_sub hs _
  have h2 : size (erase s p) ≤ d := by omega
  rw [pair_size hab hr] at h2
  rw [pair_value _ hab hr]
  have h3 : ((erase s p a : ℝ) + (erase s p b : ℝ)) ≤ d := by exact_mod_cast h2
  rcases le_total (w a) (w b) with hw | hw
  · have ht := mul_le_mul_of_nonneg_right h3 (hpos b)
    have hl := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (erase s p a) (α := ℝ))
    linarith only [ht,hl,hb]
  · have ht := mul_le_mul_of_nonneg_right h3 (hpos a)
    have hl := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (erase s p b) (α := ℝ))
    linarith only [ht,hl,ha]

def attach (O : ι → Prop) [DecidablePred O] (X : Allocation (Subtype O))
    (c : Good) : Allocation ι := fun i => if h : O i then X ⟨i,h⟩ else single c

variable [Fintype ι]

theorem attach_supply (O : ι → Prop) [DecidablePred O] (X : Allocation (Subtype O))
    (c : Good) :
    supply (attach O X c) = supply X + parcel (Fintype.card {i // ¬ O i}) c := by
  funext p
  unfold supply
  rw [← Fintype.sum_subtype_add_sum_subtype O]
  have h1 (i : Subtype O) : attach O X c i.val p = X i p := by
    simp [attach,i.property]
  have h2 (i : {i // ¬ O i}) : attach O X c i.val p = single c p := by
    simp [attach,i.property]
  simp only [h1,h2,Pi.add_apply]
  by_cases e : c = p <;> simp [parcel,single,e]

/-- An ordinary group's allocation may be combined with a separate set of c singletons. -/
theorem attach_singletons (hv : Positive v) (O : ι → Prop) [DecidablePred O]
    (d : ℕ) (hab : a ≠ b) (hs : OnPair s a b)
    (caps : Capped (fun i : Subtype O => v i.val) s (d+1))
    (ha : ∀ i, ¬ O i → (d : ℝ) * v i a ≤ v i c)
    (hb : ∀ i, ¬ O i → (d : ℝ) * v i b ≤ v i c) :
    Solvable v (s + parcel (Fintype.card {i // ¬ O i}) c) := by
  obtain ⟨X,hc,hf,hm⟩ := caps
  refine ⟨attach O X c, ?_, ?_⟩
  · unfold Complete at *
    rw [attach_supply,hc]
  intro i j p hp
  by_cases hj : O j
  · have ej : attach O X c j = X ⟨j,hj⟩ := dif_pos hj
    rw [ej] at hp ⊢
    by_cases hi : O i
    · rw [show attach O X c i = X ⟨i,hi⟩ from dif_pos hi]
      exact hf ⟨i,hi⟩ ⟨j,hj⟩ p hp
    · rw [show attach O X c i = single c from dif_neg hi, value_single]
      exact pay_by_count (v i) d hab (supported hs hc ⟨j,hj⟩) (hm _)
        (ha i hi) (hb i hi) (positive_nonnegative hv i) p hp
  · have ej : attach O X c j = single c := dif_neg hj
    rw [ej] at hp ⊢
    have he : c = p := by
      by_contra hn
      simp [single,hn] at hp
    have he' : erase (single c) p = 0 := by
      funext q
      simp [erase,he]
    rw [he',value_zero]
    exact value_nonneg (positive_nonnegative hv i) _

/-- Scarce side of the integer threshold lemma, with no bound on population.
The only valuation test on an ordinary agent is its comparison between a and b. -/
theorem sparse_three (hv : Positive v)
    (O : ι → Prop) [DecidablePred O] [Nonempty (Subtype O)]
    (d : ℕ) (hab : a ≠ b)
    (t : Subtype O → Good) (hpair : ∀ i, t i = a ∨ t i = b)
    (hta : ∀ i : Subtype O, v i.val a ≤ v i.val (t i))
    (htb : ∀ i : Subtype O, v i.val b ≤ v i.val (t i))
    (na nb : ℕ)
    (sa : na ≤ (d+1) * fans t a)
    (sb : nb ≤ (d+1) * fans t b)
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
  have hc := pair_capped hw hab hs t ht hpair (d := d+1)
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

end EFX
