import EFX.DeepSafety

noncomputable section
namespace EFX.Board.Plan
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {Z U T : Finset ι} {π : ι → ℝ} {u ν : ℕ}
variable (H : P.Plan Z u ν U T π)
include H

theorem a_stock : supply (P.init Z u ν U T) 0 ≤ P.s 0 := by
  have bound : supply (P.init Z u ν U T) 0 + P.d * (Z ∩ P.Gᶜ).card ≤
      (u+1-ν)*P.Gᶜ.card := by
    unfold supply
    rw [← sum_flag,← sum_flag,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [(P.slots Z u ν U T i).1]
    have n := H.price.unit
    have d := H.depth
    by_cases g : i ∈ P.G <;> by_cases z : i ∈ Z <;>
      simp [start,flag,g,z]
    omega
  exact Nat.le_of_add_le_add_right (bound.trans H.A)

theorem b_stock : supply (P.init Z u ν U T) 1 = P.s 1 := by
  have eq : supply (P.init Z u ν U T) 1 + (P.d+ν) * T.card = u * P.G.card + U.card := by
    unfold supply
    rw [← sum_flag,← sum_flag,← sum_flag,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(P.slots Z u ν U T i).2.1]
    have d := H.depth
    by_cases g : i ∈ P.G
    · by_cases t : i ∈ T <;> simp [units,flag,g,t]
      omega
    · have a : i ∉ U := fun h => g (H.price.sub h)
      have b : i ∉ T := fun h => g (H.price.titles h)
      simp [units,flag,g,a,b]
  exact Nat.add_right_cancel (eq.trans H.B)

theorem c_stock : supply (P.init Z u ν U T) 2 = P.s 2 := by
  have dis : Disjoint (Z \ P.G) T :=
    Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp h).2 (H.price.titles k)
  unfold supply
  simp only [fun i => (P.slots Z u ν U T i).2.2,sum_flag]
  rw [ownersAt,Finset.card_union_of_disjoint dis,H.titles,
    Finset.card_sdiff_add_card_inter,H.count]

theorem title_unraised (i : ι) (hi : i ∈ P.ownersAt Z T) :
    P.v i 0 ≤ P.v i 2 := by
  have lim : 1 ≤ P.K i := by
    by_cases g : i ∈ P.G
    · exact (P.depth_bound i).trans (sub_nonneg.mp (H.price.eligible ((H.inG g).mp hi)))
    exact P.unit.trans (H.winner i ((H.outG g).mp hi) g)
  simpa [K,le_div_iff₀ (P.pos i 0)] using lim

theorem solvable [Nonempty ι] : Solvable P.v P.s := by
  let m := P.s 0 - supply (P.init Z u ν U T) 0
  obtain ⟨x,hx,hf⟩ := H.guides.fill (P.start Z u ν) P.minimum P.raised_nonneg H.fair m
  let Y := padded (P.core Z u ν U T) 0 x
  have n : Names 0 1 2 := names_of_distinct (by decide) (by decide) (by decide)
  have done : Complete P.s Y := by
    change supply Y = supply (P.init Z u ν U T) + parcel m 0 at hx
    unfold Complete
    rw [hx]
    funext l
    rcases n.cover l with e|e|e
    · rw [e,Pi.add_apply,parcel,if_pos rfl]
      exact Nat.add_sub_of_le H.a_stock
    · rw [e,Pi.add_apply,H.b_stock]; simp [parcel]
    · rw [e,Pi.add_apply,H.c_stock]; simp [parcel]
  have b (i : ι) : Y i 1 = P.units u ν U T i := by simp [Y,padded,core,parcel]
  have c (i : ι) : Y i 2 = flag (P.ownersAt Z T) i := by simp [Y,padded,core,parcel]
  refine ⟨Y,done,n.transfer hf (fun i => (P.a_val i).symm) ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    rw [P.b_val]; exact le_max_right _ _
  · intro i hi
    change 0 < Y i 1 at hi
    rw [b] at hi
    have g : i ∈ P.G := by by_contra out; simp [units,out] at hi
    rw [P.b_val,big,max_eq_right (P.group i g)]
  · intro i
    exact (c i).le.trans (flag_le _ _)
  · intro i hi
    change 0 < Y i 2 at hi
    rw [c] at hi
    have g : i ∈ P.ownersAt Z T := by by_contra out; simp [flag,out] at hi
    rw [P.c_val,max_eq_right (H.title_unraised i g)]
  · intro i _
    rw [P.c_val]; exact le_max_right _ _

end EFX.Board.Plan
