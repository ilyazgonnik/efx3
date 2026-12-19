import EFX.SelectionData

/-! Two-group integer crossing. W consists of bonus recipients, and V of the
lower bonus recipients already raised by one unit in a tied height change. -/
noncomputable section
namespace EFX.IntegerCross
variable {ι : Type} [DecidableEq ι]
variable {G L C W V : Finset ι} {R : ι → ℝ} {v β : ℝ}
variable {D : ℕ → ℕ} {n b m : ℕ}

def active (A : Finset ι) (R : ι → ℝ) (v : ℝ) : Finset ι := A.filter fun i => v < R i

structure Data (G L C : Finset ι) (R : ι → ℝ) (v : ℝ) : Prop where
  sub : L ⊆ G
  subC : C ⊆ G
  dis : Disjoint L C
  one : 1 ≤ v
  large : ∀ i ∈ G, 1 ≤ R i
  someLow : (active L R v).Nonempty
  someC : C.Nonempty

structure Stage (G L C : Finset ι) (R : ι → ℝ) (v : ℝ)
    (W V : Finset ι) (b : ℕ) (β : ℝ) : Prop where
  sub : W ⊆ G
  start : active L R v ⊆ W
  raised : V ⊆ W ∩ L
  one : 1 ≤ β
  price : β ≤ v
  band : v - β ≤ b
  tight : (b : ℝ) ≤ v - β + 1
  tie : V.Nonempty → (b : ℝ) = v - β
  low : ∀ i ∈ L, i ∉ W → R i ≤ β
  takes : ∀ i ∈ W, i ∈ L → β ≤ R i
  upper : ∀ i ∈ W, i ∉ L → i ∉ C → ∀ j ∈ C, j ∉ W → R j ≤ β
  all : 0 < b ∨ V.Nonempty → ∀ i ∈ G, i ∉ W → R i ≤ β

def tally (L : Finset ι) (v : ℝ) (D : ℕ → ℕ) (n : ℕ) (W : Finset ι) (b : ℕ) :=
  (W ∩ L).card * (⌈v⌉₊ - b) + D (n - W.card)

def Hit (G L C : Finset ι) (R : ι → ℝ) (v : ℝ) (D : ℕ → ℕ) (n m : ℕ) :=
  ∃ W V b β, Stage G L C R v W V b β ∧ tally L v D n W b = m + V.card

theorem step (lip : ∀ x y, x ≤ y → D y + x ≤ D x + y)
    (u : W ⊆ V) (inc : V.card ≤ W.card + 1) :
    tally L v D n W b ≤ tally L v D n V b + 1 := by
  have sub : W ∩ L ⊆ V ∩ L := fun i h => by
    obtain ⟨iw,il⟩ := Finset.mem_inter.mp h
    exact Finset.mem_inter.mpr ⟨u iw,il⟩
  have co := Finset.card_le_card u
  have d := lip (n-V.card) (n-W.card) (by omega)
  have f := Nat.mul_le_mul_right (⌈v⌉₊-b) (Finset.card_le_card sub)
  unfold tally
  omega

theorem high (fail : ¬ Hit G L C R v D n m)
    (s : Stage G L C R v W ∅ b β) (ge : m ≤ tally L v D n W b) :
    m < tally L v D n W b := by
  refine lt_of_le_of_ne ge ?_
  intro eq
  exact fail ⟨W,∅,b,β,s,by simpa using eq.symm⟩

namespace Data

omit [DecidableEq ι] in
theorem active_sub (H : Data G L C R v) : active L R v ⊆ active G R v := by
  intro i hi
  obtain ⟨il,ir⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨H.sub il,ir⟩

theorem early (H : Data G L C R v) (lo : active L R v ⊆ W) (hi : W ⊆ active G R v)
    (sorted : W ⊆ L ∪ C ∨ active C R v ⊆ W) : Stage G L C R v W ∅ 0 v := by
  refine ⟨fun _ iw => (Finset.mem_filter.mp (hi iw)).1,lo,Finset.empty_subset _,
    H.one,le_rfl,by simp,by simp,by simp,?_,?_,?_,by simp⟩
  · intro i il iw
    exact le_of_not_gt fun g => iw (lo (Finset.mem_filter.mpr ⟨il,g⟩))
  · intro i iw _
    exact (Finset.mem_filter.mp (hi iw)).2.le
  · intro i iw il ic j jc jw
    rcases sorted with l|r
    · exact ((Finset.mem_union.mp (l iw)).elim il ic).elim
    exact le_of_not_gt fun g => jw (r (Finset.mem_filter.mpr ⟨jc,g⟩))

theorem early_chain (H : Data G L C R v) (lip : ∀ x y, x ≤ y → D y + x ≤ D x + y)
    (fail : ¬ Hit G L C R v D n m)
    (lo : active L R v ⊆ W) (hi : W ⊆ V) (endp : V ⊆ active G R v)
    (sorted : V ⊆ L ∪ C ∨ active C R v ⊆ W)
    (ge : m < tally L v D n W 0) : m < tally L v D n V 0 := by
  have cnt (k) (le : W.card ≤ k) (cap : k ≤ V.card) :
      ∃ Z, W ⊆ Z ∧ Z ⊆ V ∧ Z.card = k ∧ m < tally L v D n Z 0 := by
    induction k, le using Nat.le_induction with
    | base => exact ⟨W,Finset.Subset.refl _,hi,rfl,ge⟩
    | succ k _ ih =>
      obtain ⟨Z,wz,zv,cz,before⟩ := ih (by omega)
      obtain ⟨i,iv,iz⟩ := Finset.not_subset.mp (show ¬ V ⊆ Z from
        fun a => (not_le.mpr (show Z.card < V.card by omega)) (Finset.card_le_card a))
      have inc : Z ⊆ insert i Z := Finset.subset_insert _ _
      have ext : insert i Z ⊆ V := Finset.insert_subset iv zv
      have after := step (L:=L) (v:=v) (n:=n) (b:=0) lip inc (Finset.card_insert_le i Z)
      refine ⟨insert i Z,fun _ h => inc (wz h),ext,by rw [Finset.card_insert_of_notMem iz,cz],?_⟩
      apply high fail (H.early (fun _ h => inc (wz (lo h))) (fun _ h => endp (ext h))
        (sorted.imp (fun l _ h => l (ext h)) (fun l _ h => inc (wz (l h)))))
      omega
  obtain ⟨Z,_,s,c,o⟩ := cnt V.card (Finset.card_le_card hi) le_rfl
  rwa [← Finset.eq_of_subset_of_card_le s c.ge]

theorem initial (H : Data G L C R v) (lip : ∀ x y, x ≤ y → D y + x ≤ D x + y)
    (fail : ¬ Hit G L C R v D n m)
    (ge : m ≤ (active L R v).card * ⌈v⌉₊ + D (n - (active L R v).card)) :
    m < tally L v D n (active G R v) 0 := by
  have l : active L R v ⊆ L := Finset.filter_subset _ _
  have c : active C R v ⊆ C := Finset.filter_subset _ _
  have s : active L R v ∪ active C R v ⊆ active G R v := by
    intro i hi
    rcases Finset.mem_union.mp hi with il|ic
    · exact H.active_sub il
    · obtain ⟨ci,r⟩ := Finset.mem_filter.mp ic
      exact Finset.mem_filter.mpr ⟨H.subC ci,r⟩
  have sort : active L R v ∪ active C R v ⊆ L ∪ C := Finset.union_subset_union l c
  have start := H.early (Finset.Subset.refl _) H.active_sub
    (Or.inl (fun _ ih => Finset.mem_union_left _ (l ih)))
  have ge' : m < tally L v D n (active L R v) 0 := by
    apply high fail start
    simpa only [tally,Nat.sub_zero,Finset.inter_eq_left.mpr l] using ge
  have mid := H.early_chain lip fail (Finset.Subset.refl _) Finset.subset_union_left s
    (Or.inl sort) ge'
  exact H.early_chain lip fail Finset.subset_union_left s (Finset.Subset.refl _)
    (Or.inr Finset.subset_union_right) mid

end Data
end EFX.IntegerCross
