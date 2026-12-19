import EFX.IntegerCrossData

/-! The downward crossing can be found without assuming monotonic savings.
At a price tie the lower positions can be raised in any order. Between
height changes a bonus event lowers the tally by at most one. -/
noncomputable section
namespace EFX.IntegerCross
variable {ι : Type} [DecidableEq ι]
variable {G L C W V : Finset ι} {R : ι → ℝ} {v β : ℝ}
variable {D : ℕ → ℕ} {n b m : ℕ}

structure Paid (G : Finset ι) (R : ι → ℝ) (W : Finset ι) (β : ℝ) : Prop where
  sub : W ⊆ G
  takes : ∀ i ∈ W, β ≤ R i
  leaves : ∀ i ∈ G, i ∉ W → R i ≤ β

omit [DecidableEq ι] in
theorem active_paid (G : Finset ι) (R : ι → ℝ) (v : ℝ) :
    Paid G R (active G R v) v :=
  ⟨Finset.filter_subset _ _,fun _ h => (Finset.mem_filter.mp h).2.le,
    fun _ ig no => le_of_not_gt fun g => no (Finset.mem_filter.mpr ⟨ig,g⟩)⟩

namespace Data
variable {α : ℝ}

theorem stage (H : Data G L C R v) (one : 1 ≤ β) (ub : β ≤ v)
    (band : v - β ≤ b) (tight : (b : ℝ) ≤ v - β + 1)
    (paid : Paid G R W β) (sub : V ⊆ W ∩ L)
    (tie : V.Nonempty → (b : ℝ) = v - β) : Stage G L C R v W V b β := by
  refine ⟨paid.sub,?_,sub,one,ub,band,tight,tie,
    fun i il iw => paid.leaves i (H.sub il) iw,
    fun i iw _ => paid.takes i iw,
    fun _ _ _ _ j jc jw => paid.leaves j (H.subC jc) jw,fun _ => paid.leaves⟩
  intro i hi
  obtain ⟨il,ir⟩ := Finset.mem_filter.mp hi
  by_contra iw
  exact (not_le.mpr ir) ((paid.leaves i (H.sub il) iw).trans ub)

theorem expand (H : Data G L C R v) (lip : ∀ x y, x ≤ y → D y + x ≤ D x + y)
    (fail : ¬ Hit G L C R v D n m)
    (one : 1 ≤ α) (ub : β ≤ v) (price : α ≤ β)
    (band : v - α ≤ b) (tight : (b : ℝ) ≤ v - β + 1)
    (lo : Paid G R W β) (hi : Paid G R V α) (sub : W ⊆ V)
    (ge : m < tally L v D n W b) : m < tally L v D n V b := by
  have cnt (k) (le : W.card ≤ k) (cap : k ≤ V.card) :
      ∃ Z p, Z ⊆ V ∧ Z.card = k ∧ α ≤ p ∧ p ≤ β ∧ Paid G R Z p ∧
        m < tally L v D n Z b := by
    induction k, le using Nat.le_induction with
    | base => exact ⟨W,β,sub,rfl,price,le_rfl,lo,ge⟩
    | succ k _ ih =>
      obtain ⟨Z,p,zv,cz,_,pb,s,before⟩ := ih (by omega)
      obtain ⟨j,jv,jz⟩ := Finset.not_subset.mp (show ¬ V ⊆ Z from
        fun a => (not_le.mpr (show Z.card < V.card by omega)) (Finset.card_le_card a))
      obtain ⟨i,ii,best⟩ := Finset.exists_max_image (V \ Z) R
        ⟨j,Finset.mem_sdiff.mpr ⟨jv,jz⟩⟩
      obtain ⟨iv,iz⟩ := Finset.mem_sdiff.mp ii
      have inc : Z ⊆ insert i Z := Finset.subset_insert _ _
      have ext : insert i Z ⊆ V := Finset.insert_subset iv zv
      have la := hi.takes i iv
      have lp := s.leaves i (hi.sub iv) iz
      have lb := lp.trans pb
      have next : Paid G R (insert i Z) (R i) := by
        refine ⟨fun _ h => hi.sub (ext h),?_,?_⟩
        · intro x xh
          rcases Finset.mem_insert.mp xh with rfl|xz
          · exact le_rfl
          · exact lp.trans (s.takes x xz)
        · intro x xg xh
          by_cases xv : x ∈ V
          · exact best x (Finset.mem_sdiff.mpr ⟨xv,fun j => xh (inc j)⟩)
          · exact (hi.leaves x xg xv).trans la
      have after := step (L:=L) (v:=v) (n:=n) (b:=b) lip inc (Finset.card_insert_le i Z)
      refine ⟨insert i Z,R i,ext,by rw [Finset.card_insert_of_notMem iz,cz],la,lb,next,?_⟩
      apply high fail (H.stage (one.trans la) (lb.trans ub) (by linarith only [band,la])
        (by linarith only [tight,lb]) next (Finset.empty_subset _) (by simp))
      omega
  obtain ⟨Z,_,s,c,_,_,_,o⟩ := cnt V.card (Finset.card_le_card sub) le_rfl
  rwa [← Finset.eq_of_subset_of_card_le s c.ge]

theorem raise_step (H : Data G L C R v) (fail : ¬ Hit G L C R v D n m)
    (one : 1 ≤ β) (tie : (b : ℝ) = v - β) (le : b < ⌈v⌉₊)
    (paid : Paid G R W β) (ge : m < tally L v D n W b) :
    m < tally L v D n W (b+1) := by
  have eq : tally L v D n W b = tally L v D n W (b+1) + (W ∩ L).card := by
    unfold tally
    rw [show ⌈v⌉₊ - b = ⌈v⌉₊ - (b+1) + 1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  by_contra! low
  obtain ⟨V,sub,c⟩ := Finset.exists_subset_card_eq
    (s := W ∩ L) (n := tally L v D n W b - m) (by omega)
  have ub : β ≤ v := by linarith only [tie,Nat.cast_nonneg b (α := ℝ)]
  exact fail ⟨W,V,b,β,H.stage one ub tie.ge (by linarith only [tie]) paid sub
    (fun _ => tie),by omega⟩


theorem passage (H : Data G L C R v) (lip : ∀ x y, x ≤ y → D y + x ≤ D x + y)
    (fail : ¬ Hit G L C R v D n m)
    (ge : m < tally L v D n (active G R v) 0) (le : b < ⌈v⌉₊) :
    m < tally L v D n (active G R (max 1 (v-b))) b := by
  induction b with
  | zero => simpa only [Nat.cast_zero,sub_zero,max_eq_right H.one] using ge
  | succ b ih =>
    have lb : (b : ℝ) + 1 < v := by simpa using Nat.lt_ceil.mp le
    have one : 1 ≤ v - b := by linarith
    have ub : v - b ≤ v := sub_le_self _ (Nat.cast_nonneg _)
    have prev := ih (by omega)
    rw [max_eq_right one] at prev
    have step' := H.raise_step fail one (by ring) (show b < ⌈v⌉₊ by omega)
      (active_paid G R _) prev
    have p : max 1 (v - ((b+1 : ℕ):ℝ)) ≤ v - b := by
      apply max_le one
      push_cast
      linarith
    refine H.expand lip fail (le_max_left _ _) ub p ?_ ?_ (active_paid G R _)
      (active_paid G R _) ?_ step'
    · linarith only [le_max_right (1 : ℝ) (v - ((b+1 : ℕ):ℝ))]
    · push_cast; linarith
    · intro i hi
      obtain ⟨ig,ir⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨ig,p.trans_lt ir⟩

theorem crossing (H : Data G L C R v) (lip : ∀ x y, x ≤ y → D y + x ≤ D x + y)
    (left : m ≤ (active L R v).card * ⌈v⌉₊ + D (n - (active L R v).card))
    (right : L.card + D (n-G.card) ≤ m) : Hit G L C R v D n m := by
  by_contra fail
  have first := H.initial lip fail left
  have one : 1 ≤ ⌈v⌉₊ := by
    exact_mod_cast (show (1 : ℝ) ≤ (⌈v⌉₊ : ℝ) from H.one.trans (Nat.le_ceil v))
  have b : ⌈v⌉₊-1 < ⌈v⌉₊ := by omega
  have band : v - 1 ≤ ((⌈v⌉₊-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub one,Nat.cast_one]
    exact sub_le_sub_right (Nat.le_ceil v) 1
  have tight : ((⌈v⌉₊-1 : ℕ) : ℝ) ≤ v - 1 + 1 := by
    linarith only [Nat.lt_ceil.mp b]
  have result := H.passage lip fail first b
  rw [max_eq_left (by linarith only [band] : v - ((⌈v⌉₊-1 : ℕ) : ℝ) ≤ 1)] at result
  have g : Paid G R G 1 :=
    ⟨Finset.Subset.refl _,H.large,fun _ ig ng => (ng ig).elim⟩
  have last := H.expand lip fail le_rfl H.one le_rfl band tight
    (active_paid G R 1) g (Finset.filter_subset _ _) result
  rw [tally,Finset.inter_eq_right.mpr H.sub,show ⌈v⌉₊-(⌈v⌉₊-1) = 1 by omega,
    Nat.mul_one] at last
  exact (not_lt.mpr right) last

end Data
end EFX.IntegerCross
