import EFX.FillBook

noncomputable section
namespace EFX.Board
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

variable {x : ι → ℕ} {n : ℕ}

def accurate (P : Board ι) (Y : Allocation ι) :=
  ∀ a p, 0 < Y a p → P.raised a p = P.v a p

omit [DecidableEq ι] in
theorem raised_dom (P : Board ι) (a : ι) (y : Bundle) :
    value (P.v a) y ≤ value (P.raised a) y := by
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have cover : ∀ p : Good, p = 0 ∨ p = 1 ∨ p = 2 := by decide
  rcases cover p with rfl|rfl|rfl
  · exact (P.a_val a).ge
  · rw [P.b_val]; exact le_max_right _ _
  · rw [P.c_val]; exact le_max_right _ _

omit [DecidableEq ι] in
theorem accurate.value_eq {Y : Allocation ι} (e : P.accurate Y) (a : ι) :
    value (P.raised a) (Y a) = value (P.v a) (Y a) := by
  apply Finset.sum_congr rfl
  intro p _
  by_cases l : 0 < Y a p
  · rw [e a p l]
  · simp [Nat.eq_zero_of_not_pos l]

omit [DecidableEq ι] in
theorem accurate.transfer {Y : Allocation ι} (e : P.accurate Y) (f : Fair P.raised Y) :
    Fair P.v Y := by
  intro a b p hp
  rw [← e.value_eq]
  exact (P.raised_dom a _).trans (f a b p hp)

namespace Book
variable (H : P.Book q t h X r)
include H

theorem precise (x : ι → ℕ) : P.accurate (P.loaded q X x) := by
  intro a p hp
  rcases H.hit.n.cover p with rfl | rfl | rfl
  · exact P.a_val _
  · have g : a ∈ P.G := by
      by_contra out
      by_cases c : a ∈ owners X <;>
        simp [loaded,padded,cargo,lot,c,out,single,parcel] at hp
    rw [P.b_val,big,max_eq_right (P.group a g)]
  · have c : a ∈ owners X := by
      by_contra out
      by_cases g : a ∈ P.G <;> simp [loaded,padded,cargo,lot,g,out,parcel] at hp
    rw [P.c_val,max_eq_right (H.hit.wins a c)]

theorem supplies (D : P.Run q t h X n x) :
    supply (P.loaded q X x) 0 = q*(P.Gᶜ \ owners X).card + n ∧
    supply (P.loaded q X x) 1 + r = P.s 1 ∧
    supply (P.loaded q X x) 2 = P.s 2 := by
  rw [D.amount]
  simp only [cargo,Pi.add_apply,H.hit.stockB,H.hit.stockC,H.hit.countA]
  simp [parcel,beforeStock,H.stock]

theorem tag_min (a : ι) : (q : ℝ) ≤ tag q t h X a := by
  unfold tag Sweep.price
  split
  · exact H.base_le
  split
  · linarith only [H.premium]
  exact le_rfl

theorem plain_size (a : ι) (out : X a ≠ none) :
    size (P.cargo q X a) ≤ q+1 ∧ (size (P.cargo q X a) : ℝ) ≤ tag q t h X a := by
  have hz : a ∉ owners X := by simpa using out
  by_cases g : a ∈ P.G
  · by_cases u : a ∈ uppers X
    · simpa [cargo,lot,hz,g,flag,u,tag,Sweep.price] using H.premium
    · simp [cargo,lot,hz,g,flag,u,tag,Sweep.price]
  have f := H.ordinaryF (i := a) (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr g,hz⟩)
  simp [f.1,f.2]

theorem maxF (D : P.Run q t h X (n+1) x) :
    ∃ b ∈ P.Gᶜ \ owners X, 0 < x b ∧ ∀ a, size (P.loaded q X x a) ≤ q + x b := by
  obtain ⟨b,f,top⟩ := Finset.exists_max_image _ x H.openF
  have small (a : ι) (pos : 0 < x a) : x a ≤ x b ∧ size (P.loaded q X x a) ≤ q + x b := by
    have no : X a ≠ none := fun e => by rw [D.bare a e] at pos; omega
    rw [loaded,padded,size_add,size_parcel]
    by_cases g : a ∈ P.G
    · have e := (D.last a pos).2 b |>.2 (Finset.mem_compl.mp (Finset.mem_sdiff.mp f).1) g
      rw [bill,bill,(H.ordinaryF f).2] at e
      have step (k : ℕ) (le : (k : ℝ) ≤ tag q t h X a) : k + x a ≤ q + x b := by
        have aux : (k : ℝ) + x a < (q : ℝ) + x b + 1 := by linarith
        have hh : k + x a < q + x b + 1 := by exact_mod_cast aux
        omega
      exact ⟨Nat.le_of_add_le_add_left (step q (H.tag_min a)),step _ (H.plain_size a no).2⟩
    · have u : a ∈ P.Gᶜ \ owners X := Finset.mem_sdiff.mpr
        ⟨Finset.mem_compl.mpr g,by simpa using no⟩
      rw [(H.ordinaryF u).1,size_parcel]
      exact ⟨top a u,Nat.add_le_add_left (top a u) _⟩
  have pos : 0 < x b := by
    by_contra! z
    have all (a : ι) : x a = 0 := by
      by_contra h
      have := (small a (Nat.pos_of_ne_zero h)).1
      omega
    have eq : P.loaded q X x = P.cargo q X := by funext a; simp [loaded,padded,all]
    have e := congrFun D.amount 0
    rw [eq] at e
    simp [parcel] at e
  refine ⟨b,f,pos,fun a => ?_⟩
  by_cases l : 0 < x a
  · exact (small a l).2
  by_cases e : X a = none
  · rw [D.original a e,size_single]; omega
  rw [loaded,padded,size_add,size_parcel]
  have := (H.plain_size a e).1
  omega

end Book
end EFX.Board
