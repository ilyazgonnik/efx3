import EFX.SeedCost

/-!
Physical verification of the cutoff construction. After the initial seed
all unallocated goods are A. The minimum-price filling rule and the
change from raised rows to the actual values preserve every deletion.
-/
noncomputable section
namespace EFX.Board
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)
variable {U S : Finset ι} {p y : ℝ}

theorem seed_a (U S : Finset ι) (i : ι) :
    P.seed U S i 0 = P.d * flag (P.Gᶜ \ S) i := by
  by_cases s : i ∈ S <;> by_cases g : i ∈ P.G <;>
    simp [seed,s,g,single,parcel,flag]

theorem seed_b (U S : Finset ι) (i : ι) :
    P.seed U S i 1 = P.d * flag (P.G \ S) i + flag U i := by
  by_cases s : i ∈ S <;> by_cases g : i ∈ P.G <;>
    simp [seed,s,g,single,parcel,flag]

theorem seed_c (U S : Finset ι) (i : ι) :
    P.seed U S i 2 = flag S i := by
  by_cases s : i ∈ S <;> by_cases g : i ∈ P.G <;>
    simp [seed,s,g,single,parcel,flag]

theorem supply_a (U S : Finset ι) :
    supply (P.seed U S) 0 = P.d * (P.Gᶜ \ S).card := by
  simp only [supply,P.seed_a,← Finset.mul_sum,sum_flag]

theorem supply_b (U S : Finset ι) :
    supply (P.seed U S) 1 = P.d * (P.G \ S).card + U.card := by
  simp only [supply,P.seed_b,Finset.sum_add_distrib,← Finset.mul_sum,sum_flag]

theorem supply_c (U S : Finset ι) :
    supply (P.seed U S) 2 = S.card := by
  simp only [supply,P.seed_c,sum_flag]

variable {P}

theorem Ready.fair (H : P.Ready U S p y) : Fair P.raised (P.seed U S) := by
  apply (fair_iff _ _).mpr
  intro i j x hx
  obtain ⟨d,c⟩ := H.floor i
  have b : 0 ≤ big P.v 0 1 i := (P.pos i 0).le.trans (le_max_left _ _)
  have one : big P.v 0 1 i ≤ value (P.raised i) (P.seed U S i) :=
    (le_mul_of_one_le_left b P.unit).trans d
  have extra : (flag U j : ℝ) * big P.v 0 1 i ≤ big P.v 0 1 i :=
    mul_le_of_le_one_left b (by exact_mod_cast flag_le U j)
  have cover : ∀ z : Good, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  have base (ns : j ∉ S) :
      value (P.raised i) (P.seed U S j) ≤
        value (P.raised i) (P.seed U S i) + (flag U j : ℝ) * big P.v 0 1 i := by
    rw [seed,if_neg ns,value_add,value_parcel,value_parcel,P.b_val]
    refine add_le_add (le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) d) le_rfl
    split
    · exact (P.b_val i).le
    · rw [P.a_val]; exact le_max_left _ _
  rcases cover x with rfl|rfl|rfl
  · have g : j ∉ P.G := by
      intro m
      simp [P.seed_a,flag,m] at hx
    have ns : j ∉ S := by intro m; simp [P.seed_a,flag,m] at hx
    have out : j ∉ U := fun h => g (H.sub h)
    apply le_trans (base ns)
    exact add_le_add le_rfl (by simpa [flag,out] using P.raised_nonneg i 0)
  · rw [P.b_val]
    by_cases s : j ∈ S
    · rw [seed,if_pos s,value_add,value_single,value_parcel,P.b_val]
      exact add_le_add c extra
    exact (base s).trans (add_le_add le_rfl extra)
  · have s : j ∈ S := by by_contra m; simp [P.seed_c,flag,m] at hx
    rw [seed,if_pos s,value_add,value_single,value_parcel,P.b_val,add_comm]
    exact add_le_add (extra.trans one) le_rfl

theorem Ready.solvable [Nonempty ι] (H : P.Ready U S p y) : Solvable P.v P.s := by
  let m := P.s 0 - P.d * (P.Gᶜ \ S).card
  obtain ⟨Y,Q,hy,hf,_,fix⟩ := H.prices.fill P.raised_nonneg H.fair m
  have names : Names 0 1 2 := names_of_distinct (by decide) (by decide) (by decide)
  have complete : Complete P.s Y := by
    unfold Complete
    rw [hy]
    funext x
    rcases names.cover x with e|e|e
    · rw [e,Pi.add_apply,P.supply_a,parcel,if_pos rfl]
      exact Nat.add_sub_of_le H.A
    · rw [e,Pi.add_apply,P.supply_b,H.B]
      simp [parcel]
    · rw [e,Pi.add_apply,P.supply_c,H.C]
      simp [parcel]
  have hc (i : ι) : Y i 2 = flag S i := (fix i 2 (by decide)).trans (P.seed_c _ _ _)
  refine ⟨Y,complete,names.transfer hf (fun i => (P.a_val i).symm) ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    rw [P.b_val]; exact le_max_right _ _
  · intro i hi
    rw [fix i 1 (by decide),P.seed_b] at hi
    have g : i ∈ P.G := by
      by_contra ng
      have out : i ∉ U := fun e => ng (H.sub e)
      simp [flag,ng,out] at hi
    rw [P.b_val,big,max_eq_right (P.group i g)]
  · intro i
    rw [hc]; exact flag_le _ _
  · intro i hi
    rw [hc] at hi
    have s : i ∈ S := by by_contra m; simp [flag,m] at hi
    rw [P.c_val,max_eq_right (H.strong s)]
  · intro i _
    rw [P.c_val]; exact le_max_right _ _

end EFX.Board

namespace EFX
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem cut_solved : CloseCut ι := by
  intro P Z p H step
  obtain ⟨t,X,D,_,small⟩ := step
  obtain ⟨_,_,_,_,cert⟩ := D.ready H small
  exact cert.solvable

theorem after_cut_iff : ThreeTypesWithZeros ι ↔ CloseEvents ι ∧ CloseDeep ι := by
  rw [sweep_iff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,cut_solved⟩⟩

theorem original_after_cut (events : CloseEvents ι) (deep : CloseDeep ι) : Requested ι :=
  requested_of_sweep events deep cut_solved

end EFX
