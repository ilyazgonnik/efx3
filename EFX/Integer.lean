import EFX.Residual
import EFX.Rename
import Mathlib.Data.Fintype.Prod

namespace EFX

variable {ι : Type} [Fintype ι]

/-- Rounding can be made positive simultaneously at every coordinate. -/
theorem cofinal_positive [Nonempty ι] (v : Values ι) (hv : Positive v) (L : ℕ) :
    ∃ N : ℕ, L < N ∧ Positive (integralRows (floorRows N v)) := by
  classical
  let w : ι × Good → ℝ := fun x => 1 / v x.1 x.2
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨n, hn⟩ := exists_nat_gt (w x)
  let N := n + L + 1
  refine ⟨N, by unfold N; omega, ?_⟩
  intro i p
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by unfold N; omega)
  have h : 1 / v i p ≤ (N : ℝ) :=
    (hx (i,p) (Finset.mem_univ _)).trans (hn.le.trans hn')
  have h1 : (1 : ℤ) ≤ floorRows N v i p := by
    apply Int.le_floor.mpr
    simpa using (div_le_iff₀ (hv i p)).mp h
  show (0 : ℝ) < ↑(floorRows N v i p)
  exact_mod_cast (show 0 < floorRows N v i p by omega)

/-- Reduces all nonnegative real rows to positive integer rows, for the same supplies. -/
theorem integer_suffices [Nonempty ι]
    (h : ∀ (z : ι → Good → ℤ) (s : Bundle), Positive (integralRows z) →
      Solvable (integralRows z) s) : ThreeTypesWithZeros ι := by
  apply allow_zero
  intro v s hv
  apply floor_cofinal
  intro L
  obtain ⟨N,hN,hp⟩ := cofinal_positive v hv L
  exact ⟨N,hN,h _ s hp⟩

variable [DecidableEq ι] [Nonempty ι]
variable {v : Values ι} {s : Bundle} {a b c : Good}
variable {G Z : Finset ι} {d : ℕ} {h : ℝ}

omit [Nonempty ι] in
theorem residual_common (H : Residual v s a b c G Z d h)
    (order : (∀ i, v i a ≤ v i b) ∨ (∀ i, v i b ≤ v i a)) :
    Solvable v s := by
  obtain ⟨t,ht,hk⟩ := H.scarce
  have strong (p : Good) : s c ≤ (Finset.univ.filter fun i => v i p ≤ v i c).card := by
    rw [fans_card] at hk
    apply hk.le.trans
    apply Finset.card_le_card
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← he]; exact ht i p⟩
  rcases order with ha|hb
  · exact common_order_named H.n (positive_nonnegative H.pos) (H.nonempty c) H.small ha (strong b)
  · exact common_order_named H.n.flip (positive_nonnegative H.pos) (H.nonempty c) H.small hb (strong a)

/-- A remaining instance really needs both strict orders. -/
def Mixed (v : Values ι) (a b : Good) : Prop :=
  (∃ i, v i a < v i b) ∧ (∃ j, v j b < v j a)

omit [Nonempty ι] in
theorem residual_mixed (H : Residual v s a b c G Z d h)
    (hn : ¬Solvable v s) : Mixed v a b := by
  constructor
  · by_contra he
    exact hn (residual_common H (.inr fun i =>
      le_of_not_gt (fun hi => he ⟨i,hi⟩)))
  · by_contra he
    exact hn (residual_common H (.inl fun i =>
      le_of_not_gt (fun hi => he ⟨i,hi⟩)))

/-- The reduction also works for a fixed valuation matrix. -/
theorem fixed_rows (hv : Positive v) (s : Bundle)
    (r : ∀ s' a b c G Z d h, s' ≤ s → Residual v s' a b c G Z d h → Mixed v a b →
      Solvable v s') : Solvable v s := by
  obtain ⟨t,ht⟩ := favorite_exists v
  refine reduce_layers (positive_nonnegative hv) ht (fun x => x ≤ s)
    (fun x hx _ p => (Nat.sub_le _ _).trans (hx p)) ?_ s le_rfl
  intro s' hsub he
  by_cases few : FewTypes s'
  · exact few_types hv few
  have hs : ∀ p, 0 < s' p := fun p => Nat.pos_of_ne_zero (fun e => few ⟨p,e⟩)
  obtain ⟨c,hc⟩ := he
  obtain ⟨a,b,c',G,Z,d,h,H⟩ := band_exists hv hs ⟨t,c,ht,hc⟩
  by_cases hit : Sweep.Attained v s' c'
  · exact hit.solvable H.small
  by_cases dense : ∃ a' b' G' Z' d', Dense.Split v s' a' b' c' G' Z' d'
  · obtain ⟨_,_,_,_,_,D⟩ := dense
    exact D.solvable
  by_cases high : (d+1) * (Gᶜ \ Z).card < s' a ∨ (d+1) * (G \ Z).card < s' b
  · have R : Residual v s' a b c' G Z d h := ⟨H,high,dense,hit⟩
    by_contra hn
    exact hn (r _ _ _ _ _ _ _ _ hsub R (residual_mixed R hn))
  have hw (i : ι) (hi : i ∈ Z) : (d : ℝ) * Dense.big v a b i ≤ v i c' :=
    (mul_le_mul_of_nonneg_right H.lower ((hv i a).le.trans (le_max_left _ _))).trans
      (H.winner i hi)
  exact sparse_groups H.n hv H.group H.other H.count (H.count.trans_lt H.small)
    hw (by omega) (by omega)

def IntegerGap (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (z : ι → Good → ℤ) (s : Bundle) (a b c : Good) (G Z : Finset ι) (d : ℕ) (h : ℝ),
    Residual (integralRows z) s a b c G Z d h →
    Mixed (integralRows z) a b → Solvable (integralRows z) s

theorem integer_gap_iff : ThreeTypesWithZeros ι ↔ IntegerGap ι := by
  constructor
  · exact fun h z s _ _ _ _ _ _ _ H _ => h _ s (positive_nonnegative H.pos)
  · intro gap
    apply integer_suffices
    exact fun z s hv => fixed_rows hv s (fun s' a b c G Z d h _ => gap z s' a b c G Z d h)

end EFX
