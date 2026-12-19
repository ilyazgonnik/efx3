import EFX.Coordinates

namespace EFX.Dense
variable {ι : Type} [DecidableEq ι]

def flag (S : Finset ι) (i : ι) : ℕ := if i ∈ S then 1 else 0

theorem flag_le (S : Finset ι) (i : ι) : flag S i ≤ 1 := by
  unfold flag
  split <;> decide

noncomputable def big (v : Values ι) (a b : Good) (i : ι) : ℝ :=
  max (v i a) (v i b)

noncomputable def aux (v : Values ι) (a b : Good) (d : ℕ) : Values ι :=
  fun i p => if p = a then v i a else if p = b then big v a b i else (d : ℝ) * big v a b i

def base (G Z U : Finset ι) (a b c : Good) (d q : ℕ) : Allocation ι :=
  fun i =>
    let x := q - d * flag Z i
    triple a b c (if i ∈ G then 0 else x)
      (if i ∈ G then x + flag U i else 0) (flag Z i)

noncomputable def price (U : Finset ι) (u : ℝ) : ι → ℝ := fun i => if i ∈ U then u else 0

variable {v : Values ι} {a b c : Good} {G Z U : Finset ι} {d q : ℕ} {u : ℝ}

structure Setup (v : Values ι) (a b c : Good) (G Z U : Finset ι) (d q : ℕ) (u : ℝ) : Prop where
  n : Names a b c
  pos : Positive v
  depth : 1 ≤ d
  qd : d ≤ q
  group : ∀ i ∈ G, v i a ≤ v i b
  other : ∀ i ∉ G, v i b ≤ v i a
  winner : ∀ i ∈ Z, (d : ℝ) * big v a b i ≤ v i c
  loser : ∀ i ∉ Z, v i c ≤ (d : ℝ) * big v a b i
  subset : U ⊆ G
  low : ∀ i ∉ U, big v a b i ≤ u * v i a
  high : ∀ i ∈ U, u * v i a ≤ big v a b i

namespace Setup
variable (H : Setup v a b c G Z U d q u)
include H

omit [DecidableEq ι] H in
theorem A (i : ι) : aux v a b d i a = v i a := by simp [aux]
omit [DecidableEq ι] in
theorem B (i : ι) : aux v a b d i b = big v a b i := by simp [aux,H.n.ab.symm]
omit [DecidableEq ι] in
theorem C (i : ι) : aux v a b d i c = (d : ℝ) * big v a b i := by
  simp [aux,H.n.ac.symm,H.n.bc.symm]

omit [DecidableEq ι] in
theorem big_pos (i : ι) : 0 < big v a b i :=
  lt_of_lt_of_le (H.pos i a) (le_max_left _ _)

theorem baseA (i : ι) : base G Z U a b c d q i a =
    if i ∈ G then 0 else q - d * flag Z i := H.n.fst _ _ _
theorem baseB (i : ι) : base G Z U a b c d q i b =
    if i ∈ G then q - d * flag Z i + flag U i else 0 := H.n.snd _ _ _
theorem baseC (i : ι) : base G Z U a b c d q i c = flag Z i := H.n.thd _ _ _

omit [DecidableEq ι] in
theorem Cbig (i : ι) : big v a b i ≤ aux v a b d i c := by
  rw [H.C]
  exact le_mul_of_one_le_left (H.big_pos i).le (by exact_mod_cast H.depth)

omit [DecidableEq ι] in
theorem cheap (i : ι) (p : Good) : aux v a b d i a ≤ aux v a b d i p := by
  have h : aux v a b d i a ≤ big v a b i := by rw [A]; exact le_max_left _ _
  rcases H.n.cover p with e|e|e
  · rw [e]
  · rwa [e,H.B]
  · rw [e]; exact h.trans (H.Cbig i)

theorem nn : Nonnegative (aux v a b d) := by
  intro i p
  exact le_trans (by rw [A]; exact (H.pos i a).le) (H.cheap i p)

/-- The portion of value lost by seeing an a role rather than a b role. -/
theorem utility (i j : ι) :
    value (aux v a b d i) (base G Z U a b c d q j) =
      (q : ℝ) * big v a b i + (flag U j : ℝ) * big v a b i
      - ((base G Z U a b c d q j a : ℝ) * (big v a b i - v i a)) := by
  rw [H.n.utility,A,H.B,H.C,H.baseA,H.baseB,H.baseC]
  have hd : d * flag Z j ≤ q := by
    have h := Nat.mul_le_mul_left d (flag_le Z j)
    simpa using h.trans (by simpa using H.qd)
  by_cases hj : j ∈ G
  · simp only [if_pos hj,Nat.cast_add,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_zero]
    ring
  · have hu : j ∉ U := fun h => hj (H.subset h)
    simp only [if_neg hj,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_zero,
      show flag U j = 0 from if_neg hu]
    ring

theorem own (i : ι) :
    value (aux v a b d i) (base G Z U a b c d q i) =
      (q : ℝ) * big v a b i + (flag U i : ℝ) * big v a b i := by
  rw [H.utility,H.baseA]
  by_cases hi : i ∈ G
  · simp [hi]
  · simp [big,max_eq_left (H.other i hi)]

theorem upper (i j : ι) :
    value (aux v a b d i) (base G Z U a b c d q j) ≤
      (q : ℝ) * big v a b i + (flag U j : ℝ) * big v a b i := by
  rw [H.utility]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (le_max_left _ _)))

theorem fair : Fair (aux v a b d) (base G Z U a b c d q) := by
  apply (fair_iff _ _).mpr
  intro i j p hp
  have h1 := H.upper i j
  have h2 := mul_nonneg (Nat.cast_nonneg (flag U i) (α := ℝ)) (H.big_pos i).le
  rw [H.own]
  have h3 : (flag U j : ℝ) * big v a b i ≤ aux v a b d i p := by
    by_cases hj : j ∈ U
    · simp only [flag,if_pos hj,Nat.cast_one,one_mul]
      rcases H.n.cover p with he|he|he
      · rw [he,H.baseA,if_pos (H.subset hj)] at hp
        omega
      · rw [he,H.B]
      · rw [he]; exact H.Cbig i
    · simpa [flag,hj] using H.nn i p
  linarith only [h1,h2,h3]

theorem prices : Prices (aux v a b d) (base G Z U a b c d q) a (price U u) := by
  apply prices_of_support _ _ H.cheap
  intro i j
  apply (H.upper i j).trans
  rw [H.own,A]
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [price,flag,hi,hj]
  all_goals first | linarith [H.high i hi] | linarith [H.low i hi]

/-- After minimum-price filling, every b and c count is still on its original row. -/
theorem complete [Fintype ι] [Nonempty ι] (m : ℕ) :
    Solvable v (supply (base G Z U a b c d q) + parcel m a) := by
  obtain ⟨Y,Q,hs,hf,_,hfix⟩ := H.prices.fill H.nn H.fair m
  have yb (i : ι) := hfix i b H.n.ab.symm
  have yc (i : ι) := hfix i c H.n.ac.symm
  refine ⟨Y,hs,H.n.transfer hf (fun i => (A (v := v) (a := a) (b := b) (d := d) i).symm) ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    rw [H.B]
    exact le_max_right _ _
  · intro i hi
    rw [yb,H.baseB] at hi
    have h : i ∈ G := by by_contra he; simp [he] at hi
    rw [H.B,big,max_eq_right (H.group i h)]
  · intro i
    rw [yc,H.baseC]
    exact flag_le Z i
  · intro i hi
    rw [yc,H.baseC] at hi
    have h : i ∈ Z := by by_contra he; simp [flag,he] at hi
    rw [H.C]
    exact H.winner i h
  · intro i hi
    rw [yc,H.baseC] at hi
    have h : i ∉ Z := by intro he; simp [flag,he] at hi
    rw [H.C]
    exact H.loser i h

end Setup
end EFX.Dense
