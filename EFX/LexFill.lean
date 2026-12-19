import EFX.Prices

/-! Filling in integer increments. Equal prices are resolved by a second
key, and no assertion about an unspecified small perturbation is needed. -/
namespace EFX

variable {ι : Type} {w : Values ι} {T : Allocation ι} {a : Good}
variable {P : ι → ℝ} {r : ι → ℕ}

def Before (p : ℝ) (r : ℕ) (q : ℝ) (s : ℕ) : Prop :=
  p < q ∨ (p = q ∧ r < s)

theorem before_of_le {p q : ℝ} {r s : ℕ} (le : p ≤ q) (h : r < s) : Before p r q s :=
  le.eq_or_lt.elim (fun e => Or.inr ⟨e,h⟩) Or.inl

def Guides (w : Values ι) (T : Allocation ι) (a : Good) (P : ι → ℝ) (r : ι → ℕ) : Prop :=
  ∀ (i j : ι) (m n : ℕ), value (w i) (T i) + (m : ℝ)*w i a <
    value (w i) (T j) + (n : ℝ)*w i a →
      Before (P i + m) (r i) (P j + n) (r j)

def padded (T : Allocation ι) (a : Good) (x : ι → ℕ) : Allocation ι :=
  fun i => T i + parcel (x i) a

theorem lex_min [Fintype ι] [Nonempty ι] (P : ι → ℝ) (r : ι → ℕ) :
    ∃ k, ∀ i, ¬ Before (P i) (r i) (P k) (r k) := by
  classical
  obtain ⟨j,mem,h⟩ := Finset.exists_min_image Finset.univ P Finset.univ_nonempty
  let S := Finset.univ.filter fun i => P i = P j
  have sj : j ∈ S := Finset.mem_filter.mpr ⟨mem,rfl⟩
  obtain ⟨k,sk,m⟩ := Finset.exists_min_image S r ⟨j,sj⟩
  have eq := (Finset.mem_filter.mp sk).2
  refine ⟨k,?_⟩
  intro i e
  rcases e with l | ⟨p,s⟩
  · exact (not_lt.mpr (h i (Finset.mem_univ _))) (l.trans_eq eq)
  · exact (not_lt.mpr (m i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.trans eq⟩))) s

theorem Guides.source [Fintype ι] [Nonempty ι] (g : Guides w T a P r) (x : ι → ℕ) :
    ∃ k, ∀ i, value (w i) (padded T a x k) ≤ value (w i) (padded T a x i) := by
  obtain ⟨k,h⟩ := lex_min (fun i => P i + x i) r
  refine ⟨k,?_⟩
  intro i
  simp only [padded,value_add,value_parcel]
  exact le_of_not_gt (fun e => h i (g i k (x i) (x k) e))

variable [DecidableEq ι]

theorem append_source (cheap : ∀ i p, w i a ≤ w i p) (nn : Nonnegative w)
    (fair : Fair w T) (k : ι) (src : ∀ i, value (w i) (T k) ≤ value (w i) (T i)) :
    Fair w (give T a k) := by
  apply (fair_iff _ _).mpr
  intro i j p hp
  have up : value (w i) (T i) ≤ value (w i) (give T a k i) := by
    rw [value_give]
    split <;> simp [nn i a]
  by_cases e : j = k
  · subst j
    rw [value_give,if_pos rfl,one_mul]
    exact add_le_add ((src i).trans up) (cheap i p)
  · have old : 0 < T j p := by simpa [give,e] using hp
    simpa [give,e] using ((fair_iff _ _).mp fair i j p old).trans
      (add_le_add up (le_refl (w i p)))

theorem Guides.fill [Fintype ι] [Nonempty ι] (g : Guides w T a P r) (x : ι → ℕ)
    (cheap : ∀ i p, w i a ≤ w i p) (nn : Nonnegative w)
    (seed : Fair w (padded T a x)) (n : ℕ) :
    ∃ y, supply (padded T a y) = supply (padded T a x) + parcel n a ∧
      Fair w (padded T a y) := by
  induction n with
  | zero => exact ⟨x,by simp,seed⟩
  | succ n ih =>
    obtain ⟨y,sy,hy⟩ := ih
    obtain ⟨k,src⟩ := g.source y
    let z := fun i => if i = k then y i + 1 else y i
    have eq : padded T a z = give (padded T a y) a k := by
      funext i
      by_cases e : i = k <;> simp [z,give,padded,e,parcel_succ,add_assoc]
    refine ⟨z,?_,?_⟩
    · rw [eq,supply_give,sy,parcel_succ,add_assoc]
    · rw [eq]
      exact append_source cheap nn hy k src

end EFX
