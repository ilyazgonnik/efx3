import EFX.CommonMenu
/-! Counting A units from ordinary positions that have not yet reached h. -/
noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {B : ι → ℕ} {C : Finset ι} {π S : ι → ℝ}

theorem common_charge_bound {G C : Finset ι}
    (cp : ∀ j ∈ C, h ≤ π j) (fp : ∀ j ∈ Gᶜ \ C, 0 ≤ π j) :
    (∑ i, ⌈h - π i⌉₊) ≤ (Gᶜ \ C).card * ⌈h⌉₊ +
      ∑ i ∈ G \ C, ⌈h - π i⌉₊ := by
  let f := Gᶜ \ C
  let g := G \ C
  have upper (i : ι) : ⌈h - π i⌉₊ ≤
      flag f i * ⌈h⌉₊ + if i ∈ g then ⌈h - π i⌉₊ else 0 := by
    by_cases c : i ∈ C
    · rw [Nat.ceil_eq_zero.mpr (sub_nonpos.mpr (cp i c))]
      exact Nat.zero_le _
    by_cases m : i ∈ G
    · have l : i ∈ g := Finset.mem_sdiff.mpr ⟨m,c⟩
      rw [if_pos l]
      exact Nat.le_add_left _ _
    have a : i ∈ f := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr m,c⟩
    rw [flag,if_pos a,one_mul]
    exact (Nat.ceil_mono (sub_le_self h (fp i a))).trans (Nat.le_add_right _ _)
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => upper i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_flag,← Finset.sum_filter] at b
  have fe : Finset.univ.filter (fun i => i ∈ g) = g := by ext; simp
  rw [fe] at b
  exact b

theorem Book.original_lower (H : P.Book q t h X r) :
    (P.Gᶜ \ owners X).card * ⌈h⌉₊ +
      ((P.G \ owners X).card - (uppers X).card) * ⌈h - q⌉₊ ≤ P.originalCost q t h X := by
  apply Nat.add_le_add_left
  let g := P.G \ owners X
  have u : uppers X ⊆ g := H.hit.extra
  have l : ∑ i ∈ g \ uppers X, ⌈h - tag q t h X i⌉₊ =
      (g.card - (uppers X).card) * ⌈h - q⌉₊ := by
    rw [← Finset.card_sdiff_of_subset u]
    refine Eq.trans (Finset.sum_congr rfl (g := fun _ => ⌈h - q⌉₊) ?_) ?_
    · intro i m
      obtain ⟨gi,nu⟩ := Finset.mem_sdiff.mp m
      have no := (Finset.mem_sdiff.mp gi).2
      rw [tag,Sweep.price,if_neg no,if_neg nu]
    simp
  rw [← l]
  exact Finset.sum_le_sum_of_subset (Finset.sdiff_subset)

theorem Event.cost_of_promotions (E : P.Event q t h X i j r) {C V : Finset ι} {π : ι → ℝ}
    (cm : (P.G \ C).card = (P.G \ owners X).card)
    (cf : (P.Gᶜ \ C).card = (P.Gᶜ \ owners X).card)
    (vs : V ⊆ P.G \ C) (nm : (uppers X).card ≤ V.card)
    (cp : ∀ j ∈ C, h ≤ π j) (fp : ∀ j ∈ P.Gᶜ \ C, 0 ≤ π j)
    (gp : ∀ j ∈ P.G \ C, (q : ℝ) ≤ π j) (vp : ∀ j ∈ V, h ≤ π j) :
    ∑ i, ⌈h - π i⌉₊ ≤ P.originalCost q t h X := by
  refine le_trans (common_charge_bound cp fp) (le_trans ?_ E.book.original_lower)
  rw [cf]
  apply Nat.add_le_add_left
  have e : ∑ i ∈ V, ⌈h - π i⌉₊ = 0 := Finset.sum_eq_zero
    (fun i hi => Nat.ceil_eq_zero.mpr (sub_nonpos.mpr (vp i hi)))
  rw [← Finset.sum_sdiff vs,e,add_zero]
  refine le_trans (Finset.sum_le_sum (g := fun _ => ⌈h - q⌉₊) ?_) ?_
  · exact fun i hi => Nat.ceil_mono (sub_le_sub_left (gp i (Finset.mem_sdiff.mp hi).1) h)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_sdiff_of_subset vs,cm]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left nm _)

end EFX.Board
