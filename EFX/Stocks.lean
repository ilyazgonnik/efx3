import EFX.Dense
import Mathlib.Data.Finset.BooleanAlgebra

namespace EFX.Dense

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {v : Values ι} {a b c : Good} {G Z U : Finset ι} {d q : ℕ} {u : ℝ} {s : Bundle}

theorem sum_flag (S : Finset ι) : (∑ i, flag S i) = S.card := by
  simp [flag]

namespace Setup
variable (H : Setup v a b c G Z U d q u)
include H

theorem countA :
    supply (base G Z U a b c d q) a + d * (Z ∩ Gᶜ).card = q * Gᶜ.card := by
  unfold supply
  rw [← sum_flag,← sum_flag,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [H.baseA]
  have h := H.qd
  by_cases hi : i ∈ G <;> by_cases hz : i ∈ Z <;> simp [flag,hi,hz]
  omega

theorem countB :
    supply (base G Z U a b c d q) b + d * (Z ∩ G).card = q * G.card + U.card := by
  unfold supply
  rw [← sum_flag,← sum_flag,← sum_flag,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [H.baseB]
  have h := H.qd
  by_cases hi : i ∈ G
  · by_cases hz : i ∈ Z <;> simp [flag,hi,hz]
    omega
  · have hu : i ∉ U := fun h' => hi (H.subset h')
    simp [flag,hi,hu]

theorem countC : supply (base G Z U a b c d q) c = Z.card := by
  simp only [supply,H.baseC,sum_flag]

theorem match_stock [Nonempty ι]
    (sa : q * Gᶜ.card ≤ s a + d * (Z ∩ Gᶜ).card)
    (sb : q * G.card + U.card = s b + d * (Z ∩ G).card)
    (sc : Z.card = s c) : Solvable v s := by
  let X := base G Z U a b c d q
  have hA : supply X a ≤ s a := by
    have h := H.countA
    unfold X
    omega
  have hB : supply X b = s b := Nat.add_right_cancel (H.countB.trans sb)
  have hC : supply X c = s c := H.countC.trans sc
  have h : supply X + parcel (s a - supply X a) a = s := by
    funext p
    rcases H.n.cover p with e|e|e
    · rw [e,Pi.add_apply,parcel,if_pos rfl]
      omega
    · rw [e,Pi.add_apply,hB]
      simp [parcel,H.n.ab]
    · rw [e,Pi.add_apply,hC]
      simp [parcel,H.n.ac]
  rw [← h]
  exact H.complete _

end Setup

/-- Fixed groups and a depth. The relative value of c is separated at d. -/
structure Split (v : Values ι) (s : Bundle) (a b c : Good) (G Z : Finset ι) (d : ℕ) : Prop where
  n : Names a b c
  pos : Positive v
  depth : 1 ≤ d
  group : ∀ i ∈ G, v i a ≤ v i b
  other : ∀ i ∉ G, v i b ≤ v i a
  winner : ∀ i ∈ Z, (d : ℝ) * big v a b i ≤ v i c
  loser : ∀ i ∉ Z, v i c ≤ (d : ℝ) * big v a b i
  count : Z.card = s c
  abundantA : d * Gᶜ.card ≤ s a + d * (Z ∩ Gᶜ).card
  abundantB : d * G.card ≤ s b + d * (Z ∩ G).card

variable [Nonempty ι]

namespace Split
variable (D : Split v s a b c G Z d)
include D

omit [Nonempty ι] in
theorem flip : Split v s b a c Gᶜ Z d := by
  have he (i : ι) : big v b a i = big v a b i := max_comm _ _
  refine ⟨D.n.flip,D.pos,D.depth,?_,?_,?_,?_,D.count,?_,D.abundantA⟩
  · intro i h
    exact D.other i (by simpa using h)
  · intro i h
    exact D.group i (by simpa using h)
  · intro i h
    rw [he]
    exact D.winner i h
  · intro i h
    rw [he]
    exact D.loser i h
  · simpa using D.abundantB

theorem choose_upper (qd : d ≤ q) (e : ℕ) (he : e ≤ G.card) :
    ∃ (U : Finset ι) (t : ℝ), U.card = e ∧ Setup v a b c G Z U d q t := by
  let r := fun i => if i ∈ G then big v a b i / v i a else (0 : ℝ)
  have h : G ⊆ (Finset.univ.filter fun i => 1 ≤ r i) := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [r]
    rw [if_pos hi, le_div_iff₀ (D.pos i a), one_mul]
    exact le_max_left _ _
  obtain ⟨U,t,hu,ht,hin,hout⟩ := selectTop r e (he.trans (Finset.card_le_card h))
  have sub : U ⊆ G := by
    intro i hi
    by_contra hn
    have h' := ht.trans (hin i hi)
    norm_num [r,hn] at h'
  refine ⟨U,t,hu,⟨D.n,D.pos,D.depth,qd,D.group,D.other,D.winner,D.loser,sub,?_,?_⟩⟩
  · intro i hi
    by_cases hg : i ∈ G
    · apply (div_le_iff₀ (D.pos i a)).mp
      simpa [r,hg] using hout i hi
    · rw [big,max_eq_left (D.other i hg)]
      exact le_mul_of_one_le_left (D.pos i a).le ht
  · intro i hi
    apply (le_div_iff₀ (D.pos i a)).mp
    simpa [r,sub hi] using hin i hi

theorem oriented (hg : 0 < G.card)
    (h : (s b + d * (Z ∩ G).card) * Gᶜ.card ≤
      (s a + d * (Z ∩ Gᶜ).card) * G.card) : Solvable v s := by
  let B := s b + d * (Z ∩ G).card
  let A := s a + d * (Z ∩ Gᶜ).card
  let q := B / G.card
  let e := B % G.card
  have hsum : q * G.card + e = B := Nat.div_add_mod' B G.card
  have he : e < G.card := Nat.mod_lt _ hg
  have hq : d ≤ q := (Nat.le_div_iff_mul_le hg).mpr D.abundantB
  have ha : q * Gᶜ.card ≤ A := by
    apply Nat.le_of_mul_le_mul_right _ hg
    calc
      q * Gᶜ.card * G.card = (q * G.card) * Gᶜ.card := by ring
      _ ≤ B * Gᶜ.card := Nat.mul_le_mul_right _ (by omega)
      _ ≤ A * G.card := h
  obtain ⟨U,t,hu,H⟩ := D.choose_upper hq e he.le
  exact H.match_stock ha (by rw [hu]; exact hsum) D.count

theorem solvable : Solvable v s := by
  have hcard : G.card + Gᶜ.card = Fintype.card ι := Finset.card_add_card_compl G
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  by_cases hg : G.card = 0
  · apply D.flip.oriented (by omega)
    simp [hg]
  by_cases hf : Gᶜ.card = 0
  · apply D.oriented (by omega)
    simp [hf]
  rcases le_total ((s b + d * (Z ∩ G).card) * Gᶜ.card)
    ((s a + d * (Z ∩ Gᶜ).card) * G.card) with h|h
  · exact D.oriented (by omega) h
  · apply D.flip.oriented (by omega)
    simpa using h

end Split

end EFX.Dense
