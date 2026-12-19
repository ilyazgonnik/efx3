import EFX.Attained
import EFX.Limits

namespace EFX
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {v : Values ι} {s : Bundle} {a b c : Good}

/-- A price threshold separating the chosen k bidders from the rest. -/
structure Band (v : Values ι) (s : Bundle) (a b c : Good) (G Z : Finset ι)
    (d : ℕ) (h : ℝ) : Prop where
  n : Names a b c
  pos : Positive v
  nonempty : ∀ p, 0 < s p
  scarce : ∃ t : ι → Good, Favorite v t ∧ s c < fans t c
  small : s c < Fintype.card ι
  group : ∀ i ∈ G, v i a ≤ v i b
  other : ∀ i ∉ G, v i b ≤ v i a
  count : Z.card = s c
  depth : 1 ≤ d
  lower : (d : ℝ) ≤ h
  upper : h < (d : ℝ) + 1
  winner : ∀ i ∈ Z, h * big v a b i ≤ v i c
  loser : ∀ i ∉ Z, v i c ≤ h * big v a b i

/-- No solvability premise is hidden in these tests. They are numerical conditions. -/
structure Residual (v : Values ι) (s : Bundle) (a b c : Good)
    (G Z : Finset ι) (d : ℕ) (h : ℝ) : Prop extends Band v s a b c G Z d h where
  outsideSparse : (d+1) * (Gᶜ \ Z).card < s a ∨ (d+1) * (G \ Z).card < s b
  outsideDense : ¬ ∃ a' b' G' Z' d', Split v s a' b' c G' Z' d'
  skipped : ¬ Attained v s c

def Remaining (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (v : Values ι) (s : Bundle) (a b c : Good) (G Z : Finset ι) (d : ℕ) (h : ℝ),
    Residual v s a b c G Z d h → Solvable v s

variable [Nonempty ι]

theorem band_exists (hv : Positive v) (hs : ∀ p, 0 < s p) (hc : Scarce v s) :
    ∃ a b c G Z d h, Band v s a b c G Z d h := by
  classical
  obtain ⟨t,c,ht,hk⟩ := hc
  have names : ∀ p : Good, ∃ a b : Good, a ≠ b ∧ a ≠ p ∧ b ≠ p := by decide
  obtain ⟨a,b,e1,e2,e3⟩ := names c
  have n := names_of_distinct e1 e2 e3
  have hsmall : s c < Fintype.card ι := by
    apply lt_of_lt_of_le hk
    rw [fans_card]
    simpa using Finset.card_le_card
      (Finset.filter_subset (fun i => t i = c) (Finset.univ : Finset ι))
  let G := Finset.univ.filter fun i => v i a ≤ v i b
  let r := fun i => v i c / big v a b i
  have hpos (i : ι) : 0 < big v a b i := (hv i a).trans_le (le_max_left _ _)
  have ht' : s c ≤ (Finset.univ.filter fun i => 1 ≤ r i).card := by
    apply hk.le.trans
    rw [fans_card]
    apply Finset.card_le_card
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (le_div_iff₀ (hpos i)).mpr ?_⟩
    rw [one_mul,← he]
    exact max_le (ht i a) (ht i b)
  obtain ⟨Z,h,he,hh,win,lose⟩ := selectTop r (s c) ht'
  have h0 : 0 ≤ h := zero_le_one.trans hh
  refine ⟨a,b,c,G,Z,⌊h⌋₊,h,n,hv,hs,⟨t,ht,hk⟩,hsmall,?_,?_,he,?_,Nat.floor_le h0,
    Nat.lt_floor_add_one h,?_,?_⟩
  · exact fun i hi => (Finset.mem_filter.mp hi).2
  · intro i hi
    exact le_of_not_ge fun h' => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
  · exact Nat.le_floor (by simpa using hh)
  · exact fun i hi => (le_div_iff₀ (hpos i)).mp (win i hi)
  · exact fun i hi => (div_le_iff₀ (hpos i)).mp (lose i hi)

theorem residual_suffices (r : Remaining ι) : ThreeTypesWithZeros ι := by
  apply allow_zero
  apply from_scarce
  intro v s hv hs hc
  obtain ⟨a,b,c,G,Z,d,h,H⟩ := band_exists hv hs hc
  by_cases hit : Attained v s c
  · exact hit.solvable H.small
  by_cases dense : ∃ a' b' G' Z' d', Split v s a' b' c G' Z' d'
  · obtain ⟨_,_,_,_,_,D⟩ := dense
    exact D.solvable
  by_cases high : (d+1) * (Gᶜ \ Z).card < s a ∨ (d+1) * (G \ Z).card < s b
  · exact r v s a b c G Z d h ⟨H,high,dense,hit⟩
  have hw (i : ι) (hi : i ∈ Z) : (d : ℝ) * big v a b i ≤ v i c :=
    (mul_le_mul_of_nonneg_right H.lower ((hv i a).le.trans (le_max_left _ _))).trans
      (H.winner i hi)
  exact sparse_groups H.n hv H.group H.other H.count (H.count.trans_lt H.small)
    hw (by omega) (by omega)

theorem remaining_iff : ThreeTypesWithZeros ι ↔ Remaining ι :=
  ⟨fun h v s _ _ _ _ _ _ _ H => h v s (positive_nonnegative H.pos), residual_suffices⟩

end EFX
