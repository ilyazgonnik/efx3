import EFX.Stocks
import EFX.Sparse
import Mathlib.Data.Real.Archimedean

namespace EFX
open Dense
variable {ι : Type} [DecidableEq ι] [Fintype ι] {v : Values ι} {s : Bundle}
variable {a b c : Good} {G Z : Finset ι} {d : ℕ}

theorem card_double_neg (Z : Finset ι) : Fintype.card {i // ¬ i ∉ Z} = Z.card := by
  simp

theorem count_outside (Z S : Finset ι) (t : {i // i ∉ Z} → Good) (p : Good)
    (he : ∀ i, t i = p ↔ i.val ∈ S) : fans t p = (S \ Z).card := by
  have h := Finset.sum_subtype (p := fun i => i ∉ Z) (F := inferInstance) Zᶜ
    (fun i => by simp) (fun i => flag S i)
  have eq : (∑ i ∈ Zᶜ, flag S i) = (S \ Z).card := by
    simp [flag,Finset.sdiff_eq_inter_compl,
      Finset.inter_comm]
  rw [eq] at h
  rw [h]
  unfold fans supply layer
  apply Finset.sum_congr rfl
  intro i _
  simp [single,he,flag]

theorem sparse_groups (n : Names a b c) (hv : Positive v)
    (hG : ∀ i ∈ G, v i a ≤ v i b) (hF : ∀ i ∉ G, v i b ≤ v i a)
    (hk : Z.card = s c) (hsmall : Z.card < Fintype.card ι)
    (winner : ∀ i ∈ Z, (d : ℝ) * big v a b i ≤ v i c)
    (ha : s a ≤ (d+1) * (Gᶜ \ Z).card)
    (hb : s b ≤ (d+1) * (G \ Z).card) : Solvable v s := by
  haveI : Nonempty {i // i ∉ Z} := by
    have hh : ¬ (Finset.univ : Finset ι) ⊆ Z := by
      intro h
      have ht := Finset.card_le_card h
      rw [Finset.card_univ] at ht
      omega
    obtain ⟨i,_,hi⟩ := Finset.not_subset.mp hh
    exact ⟨⟨i,hi⟩⟩
  let t : {i // i ∉ Z} → Good := fun i => if i.val ∈ G then b else a
  have fa : fans t a = (Gᶜ \ Z).card := by
    apply count_outside
    intro i
    by_cases hi : i.val ∈ G <;> simp [t,hi,n.ab.symm]
  have fb : fans t b = (G \ Z).card := by
    apply count_outside
    intro i
    by_cases hi : i.val ∈ G <;> simp [t,hi,n.ab]
  have h : Solvable v (parcel (s a) a + parcel (s b) b +
      parcel (Fintype.card {i // ¬ i ∉ Z}) c) := by
    refine sparse_three hv (fun i => i ∉ Z) d n.ab t ?_ ?_ ?_ _ _ ?_ ?_ ?_ ?_
    · intro i
      unfold t
      split <;> simp
    · intro i
      unfold t
      split
      · apply hG; assumption
      · exact le_rfl
    · intro i
      unfold t
      split
      · exact le_rfl
      · apply hF; assumption
    · rwa [fa]
    · rwa [fb]
    · intro i hi
      have hm : v i a ≤ big v a b i := le_max_left _ _
      exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d)).trans
        (winner i (not_not.mp hi))
    · intro i hi
      have hm : v i b ≤ big v a b i := le_max_right _ _
      exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d)).trans
        (winner i (not_not.mp hi))
  rw [card_double_neg,hk] at h
  change Solvable v (triple a b c (s a) (s b) (s c)) at h
  rwa [n.repr s] at h

theorem abundant_groups [Nonempty ι] (n : Names a b c) (hv : Positive v)
    (hG : ∀ i ∈ G, v i a ≤ v i b) (hF : ∀ i ∉ G, v i b ≤ v i a)
    (hk : Z.card = s c) (hd : 0 < d)
    (winner : ∀ i ∈ Z, (d : ℝ) * big v a b i ≤ v i c)
    (loser : ∀ i ∉ Z, v i c ≤ (d : ℝ) * big v a b i)
    (ha : d * (Gᶜ \ Z).card ≤ s a)
    (hb : d * (G \ Z).card ≤ s b) : Solvable v s := by
  have H (T : Finset ι) (x : ℕ) (h : d * (T \ Z).card ≤ x) :
      d * T.card ≤ x + d * (Z ∩ T).card := by
    calc
      d * T.card = d * ((T \ Z).card + (T ∩ Z).card) :=
        congrArg (d * ·) (Finset.card_sdiff_add_card_inter T Z).symm
      _ ≤ _ := by rw [Nat.mul_add,Finset.inter_comm T Z]; omega
  exact (show Split v s a b c G Z d from
    ⟨n,hv,hd,hG,hF,winner,loser,hk,H _ _ ha,H _ _ hb⟩).solvable

end EFX
