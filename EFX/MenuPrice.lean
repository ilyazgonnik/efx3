import EFX.Premium

/-! Supporting prices for two binary decisions. The surcharge y is charged
only to a recipient choosing both the upper role and C. -/
noncomputable section
namespace EFX.Quota
variable {ι : Type} [DecidableEq ι]
variable {G U S : Finset ι} {R D : ι → ℝ} {p y : ℝ} {k e : ℕ}

def charge (U S : Finset ι) (p y : ℝ) (j : ι) :=
  if j ∈ U then (if j ∈ S then p else p-y) else 0

def net (R D : ι → ℝ) (U S : Finset ι) (p y : ℝ) (i j : ι) :=
  (if j ∈ U then R i else 0) + (if j ∈ S then D i else 0) - charge U S p y j

def rent (R D : ι → ℝ) (p y : ℝ) (i : ι) :=
  max 0 (D i) + max 0 (bid R D y i - p)

structure Priced (G : Finset ι) (R D : ι → ℝ) (U S : Finset ι) (p y : ℝ) : Prop where
  sign : 0 ≤ y
  inside : U ⊆ G
  accept : Accept G D y U S
  upper : ∀ i ∈ U, p ≤ bid R D y i
  lower : ∀ i ∈ G, i ∉ U → bid R D y i ≤ p

theorem net_le (R D : ι → ℝ) (U S : Finset ι) (p y : ℝ) (i j : ι) :
    net R D U S p y i j ≤ rent R D p y i := by
  have a : R i ≤ bid R D y i := le_max_left _ _
  have b : R i - max 0 (D i) + y ≤ bid R D y i := le_max_right _ _
  have c := le_max_left (0 : ℝ) (D i)
  have d := le_max_right (0 : ℝ) (D i)
  have l := le_max_left (0 : ℝ) (bid R D y i - p)
  have h := le_max_right (0 : ℝ) (bid R D y i - p)
  by_cases u : j ∈ U <;> by_cases s : j ∈ S <;>
    simp only [net,rent,charge,u,s,if_true,if_false] <;> linarith

theorem Priced.own (Q : Priced G R D U S p y) {i : ι} (ig : i ∈ G) :
    net R D U S p y i i = rent R D p y i := by
  by_cases u : i ∈ U
  · have e := max_eq_right (sub_nonneg.mpr (Q.upper i u))
    unfold rent
    rw [e]
    by_cases s : i ∈ S
    · have d := Q.accept.take i s
      rw [cost,if_pos u] at d
      have b : bid R D y i = R i := by
        apply max_eq_left
        unfold gain
        linarith only [d,le_max_right 0 (D i)]
      simp only [net,charge,if_pos u,if_pos s,b,max_eq_right (Q.sign.trans d)]
      ring
    · have d := Q.accept.leave i ig s
      rw [cost,if_pos u] at d
      have b : bid R D y i = R i - max 0 (D i) + y := by
        apply max_eq_right
        unfold gain
        linarith only [show max 0 (D i) ≤ y from max_le Q.sign d]
      simp only [net,charge,if_pos u,if_neg s,b]
      ring
  · have e := max_eq_left (sub_nonpos.mpr (Q.lower i ig u))
    by_cases s : i ∈ S
    · have d := Q.accept.take i s
      rw [cost,if_neg u] at d
      simp only [net,charge,rent,if_neg u,if_pos s,e,max_eq_right d]
      ring
    · have d := Q.accept.leave i ig s
      rw [cost,if_neg u] at d
      simp only [net,charge,rent,if_neg u,if_neg s,e,max_eq_left d]
      ring

theorem Priced.lower_bound (Q : Priced G R D U S p y) (one : ∀ i ∈ G, 1 ≤ R i)
    (room : U.card + S.card < G.card) : 1 + y ≤ p := by
  have out : ¬ G ⊆ U ∪ S := by
    intro h
    exact (not_le.mpr room) ((Finset.card_le_card h).trans (Finset.card_union_le _ _))
  obtain ⟨i,ig,no⟩ := Finset.not_subset.mp out
  have iu : i ∉ U := fun h => no (Finset.mem_union_left _ h)
  have iz : i ∉ S := fun h => no (Finset.mem_union_right _ h)
  have d := Q.accept.leave i ig iz
  rw [cost,if_neg iu] at d
  have step : gain R D i + y ≤ p := le_trans (le_max_right _ _) (Q.lower i ig iu)
  rw [gain,max_eq_left d,sub_zero] at step
  exact le_trans (add_le_add (one i ig) le_rfl) step

theorem price_exists (h : Top G (bid R D y) U) (a : Accept G D y U S) (hy : 0 ≤ y)
    (room : U.card < G.card) : ∃ p, Priced G R D U S p y := by
  obtain ⟨p,upper,lower⟩ := h.price room
  exact ⟨p,hy,h.sub,a,upper,lower⟩

theorem Priced.adjust (Q : Priced G R D U S p y) {L : ι → ℝ}
    (more : ∀ i, D i ≤ L i) (cap : ∀ i, L i ≤ max 0 (D i)) :
    Priced G R L U S p y := by
  have eq : bid R L y = bid R D y := by
    funext i
    have h := le_antisymm (max_le (le_max_left _ _) (cap i)) (max_le_max le_rfl (more i))
    rw [bid,bid,gain,gain,h]
  refine ⟨Q.sign,Q.inside,⟨Q.accept.sub,fun i hi => (Q.accept.take i hi).trans (more i),?_⟩,
    by rw [eq]; exact Q.upper,by rw [eq]; exact Q.lower⟩
  intro i ig out
  have nn : 0 ≤ cost U y i := by unfold cost; split; exact Q.sign; exact le_rfl
  exact (cap i).trans (max_le nn (Q.accept.leave i ig out))

end EFX.Quota
