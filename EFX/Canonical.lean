import EFX.Frontier
import EFX.ReturnBridge

namespace EFX
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : Values ι} {s : Bundle}
variable {a b c : Good} {G Z : Finset ι} {d : ℕ} {h : ℝ}

/-- Only one orientation is needed, with the A stock above the sparse bound. -/
theorem Band.reverse (H : Band v s a b c G Z d h) : Band v s b a c Gᶜ Z d h := by
  refine ⟨H.n.flip,H.pos,H.nonempty,H.scarce,H.small,?_,?_,H.count,H.depth,
    H.lower,H.upper,?_,?_⟩
  · exact fun i hi => H.other i (Finset.mem_compl.mp hi)
  · intro i hi
    exact H.group i (by simpa using hi)
  · intro i hi
    simpa only [big,max_comm (v i b) (v i a)] using H.winner i hi
  · intro i hi
    simpa only [big,max_comm (v i b) (v i a)] using H.loser i hi

/-- Every row is integral with the same positive first coordinate. The stock on
that coordinate exceeds the sparse bound. The other stock is unrestricted. -/
def Canonical (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (U : ℤ) (r k : ι → ℤ) (s : Bundle) (G Z : Finset ι) (d : ℕ) (h : ℝ),
    let w := integralRows (Crossing.Return.rows U r k)
    0 < U → Residual w s 0 1 2 G Z d h → Mixed w 0 1 →
    Distinguishes w s → (d+1) * (Gᶜ \ Z).card < s 0 → Solvable w s

namespace Normalize

theorem common_scale (z : ι → Good → ℤ) (hv : Positive (integralRows z)) (a : Good) :
    ∃ (U : ℤ) (m : ι → ℤ), 0 < U ∧ (∀ i, 0 < m i) ∧ ∀ i, m i * z i a = U := by
  have hz (i : ι) : 0 < z i a := by
    have h := hv i a
    unfold integralRows at h
    exact_mod_cast h
  let f := fun i => z i a
  have positive (T : Finset ι) : 0 < ∏ i ∈ T, f i := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.prod_insert hi]
      exact mul_pos (hz i) ih
  refine ⟨∏ i, f i, fun i => ∏ j ∈ Finset.univ.erase i, f j,
    positive _,fun _ => positive _,?_⟩
  intro i
  exact Finset.prod_erase_mul _ f (Finset.mem_univ i)

variable {w : Values ι} {m : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem change_values (n : Names a b c)
    (eq : ∀ i p, w i p = m i * v i (labels a b c p)) (i : ι) (x : Bundle) :
    value (w i) x = m i * value (v i) (relabel a b c x) := by
  rw [n.relabel_value]
  unfold value
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [eq,Function.comp_apply]
  ring

omit [DecidableEq ι] in
theorem transport (n : Names a b c) (pos : ∀ i, 0 < m i)
    (eq : ∀ i p, w i p = m i * v i (labels a b c p))
    (hw : Solvable w (s ∘ labels a b c)) : Solvable v s := by
  obtain ⟨X,hc,hf⟩ := hw
  apply n.relabel_solution
  refine ⟨X,hc,?_⟩
  intro i j p hp
  have hh := hf i j p hp
  rw [change_values n eq,change_values n eq,n.relabel_value,n.relabel_value] at hh
  exact le_of_mul_le_mul_left hh (pos i)

omit [Fintype ι] [DecidableEq ι] in
theorem sharp (n : Names a b c) (pos : ∀ i, 0 < m i)
    (eq : ∀ i p, w i p = m i * v i (labels a b c p)) (hd : Distinguishes v s) :
    Distinguishes w (s ∘ labels a b c) := by
  have lift (x : Bundle) (hx : x ≤ s ∘ labels a b c) : relabel a b c x ≤ s := by
    intro p
    obtain ⟨q,rfl⟩ := n.labels_surjective p
    rw [n.relabel_get]
    exact hx q
  intro i x y hx hy he
  rw [change_values n eq,change_values n eq] at he
  have hh := hd i _ _ (lift x hx) (lift y hy) (mul_left_cancel₀ (pos i).ne' he)
  funext p
  simpa only [n.relabel_get] using congrFun hh (labels a b c p)

omit [DecidableEq ι] in
theorem band (H : Band v s a b c G Z d h) (pos : ∀ i, 0 < m i)
    (eq : ∀ i p, w i p = m i * v i (labels a b c p)) :
    Band w (s ∘ labels a b c) 0 1 2 G Z d h := by
  have prod (i : ι) : h * big w 0 1 i = m i * (h * big v a b i) := by
    unfold big
    rw [eq,eq,labels_zero,labels_one]
    rcases le_total (v i a) (v i b) with h'|h'
    · rw [max_eq_right h',max_eq_right (mul_le_mul_of_nonneg_left h' (pos i).le)]
      ring
    · rw [max_eq_left h',max_eq_left (mul_le_mul_of_nonneg_left h' (pos i).le)]
      ring
  refine ⟨names_of_distinct (by decide) (by decide) (by decide),?_,fun _ => H.nonempty _,
    ?_,H.small,?_,?_,H.count,H.depth,H.lower,H.upper,?_,?_⟩
  · intro i p
    rw [eq]
    exact mul_pos (pos i) (H.pos i _)
  · obtain ⟨t,ht,hc⟩ := H.scarce
    let back := fun p => (H.n.labels_surjective p).choose
    have right (p) : labels a b c (back p) = p := (H.n.labels_surjective p).choose_spec
    refine ⟨fun i => back (t i),?_,?_⟩
    · intro i p
      rw [eq,eq,right]
      exact mul_le_mul_of_nonneg_left (ht i _) (pos i).le
    · rw [fans_card] at hc ⊢
      refine lt_of_lt_of_le hc (Finset.card_le_card ?_)
      intro i hi
      obtain ⟨hi,htc⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨hi,?_⟩
      have r := right (t i)
      rw [htc] at r ⊢
      have cover : ∀ q : Good, q = 0 ∨ q = 1 ∨ q = 2 := by decide
      rcases cover (back c) with e|e|e
      · rw [e,labels_zero] at r
        exact (H.n.ac r).elim
      · rw [e,labels_one] at r
        exact (H.n.bc r).elim
      · exact e
  · intro i hi
    rw [eq,eq]
    exact mul_le_mul_of_nonneg_left (H.group i hi) (pos i).le
  · intro i hi
    rw [eq,eq]
    exact mul_le_mul_of_nonneg_left (H.other i hi) (pos i).le
  · intro i hi
    rw [prod,eq]
    exact mul_le_mul_of_nonneg_left (H.winner i hi) (pos i).le
  · intro i hi
    rw [prod,eq]
    exact mul_le_mul_of_nonneg_left (H.loser i hi) (pos i).le

variable [Nonempty ι]

theorem oriented (gap : Canonical ι) {z : ι → Good → ℤ}
    (H : Band (integralRows z) s a b c G Z d h) (mix : Mixed (integralRows z) a b)
    (hd : Distinguishes (integralRows z) s) (high : (d+1) * (Gᶜ \ Z).card < s a) :
    Solvable (integralRows z) s := by
  obtain ⟨U,m,hU,hm,he⟩ := common_scale z H.pos a
  let r := fun i => m i * z i b
  let k := fun i => m i * z i c
  let w := integralRows (Crossing.Return.rows U r k)
  let M := fun i => (m i : ℝ)
  have pos (i) : 0 < M i := by unfold M; exact_mod_cast hm i
  have eq (i : ι) (p : Good) :
      w i p = M i * integralRows z i (labels a b c p) := by
    have cover : ∀ q : Good, q = 0 ∨ q = 1 ∨ q = 2 := by decide
    rcases cover p with rfl | rfl | rfl
    · change (U : ℝ) = (m i : ℝ) * ↑(z i a)
      exact_mod_cast (he i).symm
    · change ((m i * z i b : ℤ) : ℝ) = (m i : ℝ) * ↑(z i b)
      rw [Int.cast_mul]
    · change ((m i * z i c : ℤ) : ℝ) = (m i : ℝ) * ↑(z i c)
      rw [Int.cast_mul]
  have hw : Mixed w 0 1 := by
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := mix
    refine ⟨⟨i,?_⟩,⟨j,?_⟩⟩
    · rw [eq,eq]
      exact mul_lt_mul_of_pos_left hi (pos i)
    · rw [eq,eq]
      exact mul_lt_mul_of_pos_left hj (pos j)
  apply transport H.n pos eq
  have B := band H pos eq
  by_cases dense : ∃ a' b' G' Z' d', Split w (s ∘ labels a b c) a' b' 2 G' Z' d'
  · obtain ⟨_,_,_,_,_,D⟩ := dense
    exact D.solvable
  by_cases hit : Sweep.Attained w (s ∘ labels a b c) 2
  · exact hit.solvable B.small
  exact gap U r k _ G Z d h hU ⟨B,Or.inl high,dense,hit⟩ hw (sharp H.n pos eq hd) high

end Normalize

variable [Nonempty ι]

theorem canonical_suffices (gap : Canonical ι) : ThreeTypesWithZeros ι := by
  apply frontier_suffices
  intro z s a b c G Z d h H mix hd
  rcases H.outsideSparse with ha | hb
  · exact Normalize.oriented gap H.toBand mix hd ha
  · exact Normalize.oriented gap H.toBand.reverse ⟨mix.2,mix.1⟩ hd (by simpa using hb)

theorem canonical_iff : ThreeTypesWithZeros ι ↔ Canonical ι := by
  refine ⟨?_,canonical_suffices⟩
  intro all U r k s G Z d h
  dsimp only
  intro _ H _ _ _
  exact all _ _ (positive_nonnegative H.pos)

theorem requested_of_canonical (gap : Canonical ι) : Requested ι :=
  requested_of_frontier (frontier_iff.mp (canonical_suffices gap))

end EFX
