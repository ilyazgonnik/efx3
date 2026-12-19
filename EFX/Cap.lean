import EFX.Reduction

namespace EFX
variable {ι : Type} [Fintype ι] {v : Values ι} {s : Bundle}

/-- Complete EFX, with an upper bound on the number of physical items per agent. -/
def Capped (v : Values ι) (s : Bundle) (d : ℕ) : Prop :=
  ∃ X, Complete s X ∧ Fair v X ∧ ∀ i, size (X i) ≤ d

@[simp] theorem size_parcel (n : ℕ) (a : Good) : size (parcel n a) = n := by
  simp [size,parcel]

@[simp] theorem size_single (a : Good) : size (single a) = 1 := by
  simp [size,single]

theorem onPair_sub {a c : Good} (hs : OnPair s a c) (x : Bundle) :
    OnPair (s - x) a c := by
  intro p ha hc
  simp [hs p ha hc]

theorem supported {X : Allocation ι} {a c : Good} (hs : OnPair s a c)
    (hc : Complete s X) (i : ι) : OnPair (X i) a c := by
  intro p ha hpc
  exact Nat.eq_zero_of_le_zero ((complete_le hc i p).trans (hs p ha hpc).le)

theorem pair_value {a c : Good} (w : Row) (hac : a ≠ c) (hs : OnPair s a c) :
    value w s = (s a : ℝ) * w a + (s c : ℝ) * w c := by
  have h := congrArg (value w) (pair_stock hac hs)
  rw [value_add,value_parcel,value_parcel] at h
  exact h.symm

theorem pair_size {a c : Good} (hac : a ≠ c) (hs : OnPair s a c) :
    size s = s a + s c := by
  have h := congrArg size (pair_stock hac hs)
  rw [size_add,size_parcel,size_parcel] at h
  exact h.symm

omit [Fintype ι] in
/-- If one c-free observer has fewer than d items, no bundle can exceed d.
This uses deletion of c even when c is expensive to the observer. -/
theorem capped_by_witness {X : Allocation ι} {a c : Good} {d : ℕ}
    (hv : Positive v) (hac : a ≠ c) (hx : ∀ j, OnPair (X j) a c)
    (hbin : ∀ j, X j c ≤ 1) (hf : Fair v X) (i : ι)
    (hi : X i c = 0) (hsmall : X i a < d) :
    ∀ j, size (X j) ≤ d := by
  intro j
  rw [pair_size hac (hx j)]
  have valI : value (v i) (X i) = (X i a : ℝ) * v i a := by
    rw [pair_value _ hac (hx i),hi]
    simp
  have pos := hv i a
  have hcap := hbin j
  by_cases hj : 0 < X j c
  · have he : X j c = 1 := by omega
    have h := (fair_iff _ _).mp hf i j c hj
    rw [valI,pair_value _ hac (hx j),he,Nat.cast_one,one_mul] at h
    have h' : (X j a : ℝ) ≤ (X i a : ℝ) :=
      (mul_le_mul_iff_left₀ pos).mp (le_of_add_le_add_right h)
    have h'' : X j a ≤ X i a := by exact_mod_cast h'
    omega
  · have he : X j c = 0 := by omega
    by_cases hja : 0 < X j a
    · have h := (fair_iff _ _).mp hf i j a hja
      rw [valI,pair_value _ hac (hx j),he,Nat.cast_zero,zero_mul,add_zero] at h
      have h' : (X j a : ℝ) ≤ (X i a : ℝ) + 1 := by
        apply (mul_le_mul_iff_left₀ pos).mp
        rwa [add_mul,one_mul]
      have h'' : X j a ≤ X i a + 1 := by exact_mod_cast h'
      omega
    · omega

theorem fans_split (t : ι → Good) {a c : Good} (hac : a ≠ c)
    (hpair : ∀ i, t i = a ∨ t i = c) :
    fans t a + fans t c = Fintype.card ι := by
  have h : OnPair (fans t) a c := by
    intro p hpa hpc
    have ha (i : ι) : t i ≠ p := by
      rcases hpair i with e|e <;> simp [e,Ne.symm hpa,Ne.symm hpc]
    simp [fans,supply,layer,single,ha]
  rw [← pair_size hac h, size_fans]

variable [Nonempty ι]

theorem scarce_capped {a c : Good} {d : ℕ} (hv : Positive v) (hd : 0 < d)
    (hac : a ≠ c) (hs : OnPair s a c)
    (t : ι → Good) (ht : Favorite v t) (hpair : ∀ i, t i = a ∨ t i = c)
    (hka : s a ≤ d * fans t a) (hkc : s c < fans t c) :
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
    exact (not_lt_of_ge (hm.trans hka)) (Nat.mul_lt_mul_of_pos_left hcard hd)
  obtain ⟨i,hi,hi'⟩ := witness
  have hz : X i c = 0 := by
    rw [hfix i c (Ne.symm hac)]
    simp [seed,(Finset.mem_sdiff.mp hi).2]
  exact ⟨X,hX,hf,capped_by_witness hv hac (supported hs hX) hbin hf i hz hi'⟩

theorem pair_capped {a b : Good} {d : ℕ}
    (hv : Positive v) (hab : a ≠ b) (hs : OnPair s a b)
    (t : ι → Good) (ht : Favorite v t) (hpair : ∀ i, t i = a ∨ t i = b)
    (ha : s a ≤ d * fans t a) (hb : s b ≤ d * fans t b) :
    Capped v s d := by
  induction d generalizing s with
  | zero =>
    have hzero : s = 0 := by
      funext p
      by_cases h : p = a
      · simpa [h] using ha
      by_cases h' : p = b
      · simpa [h'] using hb
      exact hs p h h'
    subst s
    exact ⟨0,by simp [Complete,supply,funext_iff],by simp [Fair],by simp [size]⟩
  | succ d ih =>
    by_cases hb' : s b < fans t b
    · exact scarce_capped hv (Nat.succ_pos _) hab hs t ht hpair ha hb'
    by_cases ha' : s a < fans t a
    · exact scarce_capped hv (Nat.succ_pos _) (Ne.symm hab)
        (fun p hp hp' => hs p hp' hp) t ht (fun i => (hpair i).symm) hb ha'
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

end EFX
