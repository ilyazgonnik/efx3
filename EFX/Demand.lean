import EFX.Threshold

namespace EFX.Sweep
open Dense

variable {ι : Type} [DecidableEq ι]
variable {v : Values ι} {s : Bundle} {a b c : Good} {G Z U : Finset ι}
variable {q : ℕ} {t h : ℝ}

noncomputable def w (v : Values ι) (a b c : Good) : Values ι :=
  fun i p => if p = a then v i a else if p = b then big v a b i else max (v i a) (v i c)

def lot (G Z U : Finset ι) (a b c : Good) (q : ℕ) : Allocation ι :=
  fun i => if i ∈ Z then single c else
    if i ∈ G then parcel (q + flag U i) b else parcel q a

noncomputable def price (Z U : Finset ι) (q : ℕ) (t h : ℝ) : ι → ℝ :=
  fun i => if i ∈ Z then h else if i ∈ U then (q : ℝ) + t else q

noncomputable def low (v : Values ι) (a b : Good) (q : ℕ) (i : ι) :=
  (q : ℝ) * big v a b i - (q : ℝ) * v i a
noncomputable def high (v : Values ι) (a b : Good) (q : ℕ) (t : ℝ) (i : ι) :=
  ((q : ℝ) + 1) * big v a b i - ((q : ℝ) + t) * v i a
noncomputable def title (v : Values ι) (a c : Good) (h : ℝ) (i : ι) :=
  max (v i a) (v i c) - h * v i a

/-- Three independent offers at a sweep point. All conditions refer only to
one agent's values and posted prices, not to EFX or existence of an allocation. -/
structure Hit (v : Values ι) (s : Bundle) (a b c : Good) (G Z U : Finset ι)
    (q : ℕ) (t h : ℝ) : Prop where
  n : Names a b c
  pos : Positive v
  group : ∀ i ∈ G, v i a ≤ v i b
  other : ∀ i ∉ G, v i b ≤ v i a
  hq : (q : ℝ) ≤ h
  wins : ∀ i ∈ Z, v i a ≤ v i c
  extra : U ⊆ G \ Z
  countB : s b = q * (G \ Z).card + U.card
  countC : s c = Z.card
  auctionC : ∀ i ∈ Z, max (low v a b q i) (high v a b q t i) ≤ title v a c h i
  auctionB : ∀ i ∈ U, max (low v a b q i) (title v a c h i) ≤ high v a b q t i
  auctionA : ∀ i ∉ Z, i ∉ U → max (high v a b q t i) (title v a c h i) ≤ low v a b q i

namespace Hit
variable (H : Hit v s a b c G Z U q t h)
include H

omit [DecidableEq ι] H in
theorem wA (i : ι) : w v a b c i a = v i a := by simp [w]
theorem wB (i : ι) : w v a b c i b = big v a b i := by simp [w,H.n.ab.symm]
theorem wC (i : ι) : w v a b c i c = max (v i a) (v i c) := by
  simp [w,H.n.ac.symm,H.n.bc.symm]

theorem cheap (i : ι) (p : Good) : w v a b c i a ≤ w v a b c i p := by
  rcases H.n.cover p with e|e|e
  · rw [e]
  · rw [e,wA,H.wB]; exact le_max_left _ _
  · rw [e,wA,H.wC]; exact le_max_left _ _

theorem nn : Nonnegative (w v a b c) := by
  intro i p
  exact (show 0 ≤ w v a b c i a by rw [wA]; exact (H.pos i a).le).trans (H.cheap i p)

theorem winners (i : ι) (hi : i ∈ Z) : (q : ℝ) * big v a b i ≤ v i c := by
  have hh := (max_le_iff.mp (H.auctionC i hi)).1
  unfold low title at hh
  rw [max_eq_right (H.wins i hi)] at hh
  have hq := mul_le_mul_of_nonneg_right H.hq (H.pos i a).le
  linarith

theorem lowValue (i j : ι) (hz : j ∉ Z) (hu : j ∉ U) :
    value (w v a b c i) (lot G Z U a b c q j) ≤ (q : ℝ) * big v a b i := by
  by_cases hg : j ∈ G
  · simp [lot,hz,hg,flag,hu,value_parcel,H.wB]
  · simp only [lot,if_neg hz,if_neg hg,value_parcel,wA]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg q)

theorem lowOwn (i : ι) (hz : i ∉ Z) (hu : i ∉ U) :
    value (w v a b c i) (lot G Z U a b c q i) = (q : ℝ) * big v a b i := by
  by_cases hg : i ∈ G
  · simp [lot,hz,hg,flag,hu,value_parcel,H.wB]
  · simp only [lot,if_neg hz,if_neg hg,value_parcel,wA]
    rw [big,max_eq_left (H.other i hg)]

theorem highValue (i j : ι) (hu : j ∈ U) :
    value (w v a b c i) (lot G Z U a b c q j) = ((q : ℝ)+1) * big v a b i := by
  obtain ⟨hg,hz⟩ := Finset.mem_sdiff.mp (H.extra hu)
  simp [lot,hz,hg,flag,hu,value_parcel,H.wB]

theorem floor (i : ι) :
    (q : ℝ) * big v a b i ≤ value (w v a b c i) (lot G Z U a b c q i) := by
  by_cases hz : i ∈ Z
  · simp only [lot,if_pos hz,value_single,H.wC]
    exact (H.winners i hz).trans (le_max_right _ _)
  by_cases hu : i ∈ U
  · rw [H.highValue i i hu]
    exact mul_le_mul_of_nonneg_right (by linarith) ((H.pos i a).le.trans (le_max_left _ _))
  · rw [H.lowOwn i hz hu]

theorem fair : Fair (w v a b c) (lot G Z U a b c q) := by
  apply (fair_iff _ _).mpr
  intro i j p hp
  by_cases hz : j ∈ Z
  · have e : p = c := by
      by_contra hn
      simp [lot,hz,single,Ne.symm hn] at hp
    rw [e,show lot G Z U a b c q j = single c from if_pos hz,value_single]
    simpa using add_le_add (value_nonneg (H.nn i) (lot G Z U a b c q i)) (le_refl (w v a b c i c))
  by_cases hu : j ∈ U
  · have hg := (Finset.mem_sdiff.mp (H.extra hu)).1
    have e : p = b := by
      by_contra hn
      simp [lot,hz,hg,parcel,Ne.symm hn] at hp
    rw [e,H.highValue i j hu,H.wB]
    linarith only [H.floor i]
  exact (H.lowValue i j hz hu).trans ((H.floor i).trans (le_add_of_nonneg_right (H.nn i p)))

theorem prices : Prices (w v a b c) (lot G Z U a b c q) a (price Z U q t h) := by
  apply prices_of_support _ _ H.cheap
  intro i j
  rw [wA]
  let best := max (low v a b q i) (max (high v a b q t i) (title v a c h i))
  have hx : value (w v a b c i) (lot G Z U a b c q j) - price Z U q t h j * v i a ≤ best := by
    by_cases hz : j ∈ Z
    · simp only [lot,price,if_pos hz,value_single,H.wC]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    by_cases hu : j ∈ U
    · rw [H.highValue i j hu]
      simp only [price,if_neg hz,if_pos hu]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · simp only [price,if_neg hz,if_neg hu]
      exact le_trans (sub_le_sub (H.lowValue i j hz hu) (le_refl ((q : ℝ) * v i a))) (le_max_left _ _)
  have hy : best ≤ value (w v a b c i) (lot G Z U a b c q i) - price Z U q t h i * v i a := by
    by_cases hz : i ∈ Z
    · simp only [lot,price,if_pos hz,value_single,H.wC]
      have H' := max_le_iff.mp (H.auctionC i hz)
      exact max_le H'.1 (max_le H'.2 le_rfl)
    by_cases hu : i ∈ U
    · rw [H.highValue i i hu]
      simp only [price,if_neg hz,if_pos hu]
      have H' := max_le_iff.mp (H.auctionB i hu)
      exact max_le H'.1 (max_le le_rfl H'.2)
    · rw [H.lowOwn i hz hu]
      simp only [price,if_neg hz,if_neg hu]
      exact max_le le_rfl (H.auctionA i hz hu)
  linarith only [hx,hy]

end Hit
end EFX.Sweep
