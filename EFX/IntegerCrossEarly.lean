import EFX.IntegerCrossG
import EFX.Active
import EFX.ActiveEnd

/-! Early stopping before all high-ratio rows receive a bonus. With
a double-flag alternative every remaining unflagged ordinary recipient
comes from an old lower slot below the threshold. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense IntegerCross
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j u x : ι}
variable {W V : Finset ι}

namespace CrossG
open Bonus

variable {C : Finset ι} {α S : ι → ℝ}

theorem low_dominance (H : P.Book q t h X r) (hard : h-q < t)
    (reg : ∀ i ∈ P.G, P.shift q h i ≠ 0)
    (L : Plan P q h C V W α S) (more : V.Nonempty) :
    (P.G \ C) \ (V ∪ W) ⊆ oldLower P X \ promote P q h X 0 := by
  obtain ⟨j,jv⟩ := more
  intro u mem
  obtain ⟨uc,miss⟩ := Finset.mem_sdiff.mp mem
  obtain ⟨g,nc⟩ := Finset.mem_sdiff.mp uc
  have nv : u ∉ V := fun h => miss (Finset.mem_union_left _ h)
  have nw : u ∉ W := fun h => miss (Finset.mem_union_right _ h)
  have own := L.own u
  simp [Bonus.netValue,Bonus.count,Bonus.bill,g,nc,flag,nv,nw] at own
  have small : P.R u ≤ h-q := by linarith only [own,L.upper j jv u,L.price u]
  have c := H.choice u
  have lo : X u = some false := by
    cases e : X u with
    | none =>
      rw [e] at c
      have eq := title_eq c
      have a := P.surplusB q t h u
      exact (reg u g (by unfold shift; linarith only [eq,a,own,L.title u,L.price u])).elim
    | some x =>
      cases x
      · rfl
      rw [e] at c
      exact (not_le.mpr hard (c.2.1.trans small)).elim
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨g,lo⟩,?_⟩
  intro no
  have val := (Finset.mem_filter.mp no).2
  linarith only [val,small,P.rho_in g]

theorem old_ceiling (_H : P.Book q t h X r) :
    (oldLower P X).card * ⌈h-(q:ℝ)⌉₊ ≤ Active.old P q t h X := by
  have sub : oldLower P X ⊆ P.G \ owners X := by
    intro u hu
    obtain ⟨g,l⟩ := Finset.mem_filter.mp hu
    simp [g,l]
  have bound := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun k => ⌈h-tag q t h X k⌉₊) sub (by intros; omega)
  have eq (k : ι) (g : k ∈ oldLower P X) : ⌈h-tag q t h X k⌉₊ = ⌈h-(q:ℝ)⌉₊ := by
    simp [tag,Sweep.price,(Finset.mem_filter.mp g).2]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,smul_eq_mul] at bound
  exact bound

theorem savings (H : P.Book q t h X r) (hard : h-q < t)
    (reg : ∀ i ∈ P.G, P.shift q h i ≠ 0)
    (L : Plan P q h C V W α S)
    (f : P.Gᶜ \ C = P.Gᶜ \ owners X)
    (many : (uppers X).card ≤ ((P.G \ C) ∩ (V ∪ W)).card)
    (cw : V.card + W.card = (uppers X).card + w)
    (room : m + P.s 2 ≤ w)
    (cap : m ≤ (promote P q h X 0).card * ⌈h-(q:ℝ)⌉₊) :
    Active.paid P h (Bonus.bill P q h C V W α) + m ≤ Active.old P q t h X := by
  by_cases more : V.Nonempty
  · have low := Finset.card_le_card (low_dominance H hard reg L more)
    have sub : promote P q h X 0 ⊆ oldLower P X := Finset.filter_subset _ _
    have lt := Finset.card_le_card sub
    have eq := Finset.card_sdiff_add_card_inter (P.G \ C) (V ∪ W)
    rw [Finset.card_sdiff_of_subset sub] at low
    refine (Nat.add_le_add L.g_cost cap).trans (le_trans ?_ (old_ceiling H))
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have a := L.g_savings H f many
  have sub : W \ C ⊆ (P.G \ C) ∩ (V ∪ W) := by
    intro i w
    obtain ⟨iw,ic⟩ := Finset.mem_sdiff.mp w
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨L.second iw,ic⟩,
      Finset.mem_union_right _ iw⟩
  have inc := Finset.card_le_card sub
  have size := Finset.card_sdiff_add_card_inter W C
  have cc : (W ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
  have z := L.copies
  rw [Finset.not_nonempty_iff_eq_empty.mp more,Finset.card_empty,zero_add] at cw
  have pos : 0 < ⌈h-q⌉₊ := Nat.ceil_pos.mpr (by linarith only [L.height])
  exact le_trans (Nat.add_le_add_left
    (le_trans (by omega) (Nat.le_mul_of_pos_right _ pos)) _) a

end CrossG
end EFX.Board.Selection
