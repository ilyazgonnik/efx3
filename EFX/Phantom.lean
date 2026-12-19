import EFX.BookStock

/-!
For inventories below the contact with C, add one fictitious unit of A.
There is a largest ordinary F bundle. Replacing one of its copies by B
costs this agent at most one A and preserves every deletion inequality.
-/
noncomputable section
namespace EFX.Board
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

variable {x : ι → ℕ} {n : ℕ}

theorem supply_change (Y : Allocation ι) (b : ι) (w : Bundle) :
    supply (Function.update Y b w) + Y b = supply Y + w := by
  funext p
  have eq : (∑ a ∈ Finset.univ.erase b, Function.update Y b w a p) =
      ∑ a ∈ Finset.univ.erase b, Y a p := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
  simp only [Pi.add_apply,supply]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b),
    ← Finset.sum_erase_add Finset.univ (fun a => Y a p) (Finset.mem_univ b),eq,Function.update_self]
  omega

namespace Book
variable (H : P.Book q t h X r)
include H

theorem price_guard (D : P.Run q t h X n x) (f : j ∈ P.Gᶜ \ owners X)
    (pos : 0 < x j) (m : ℕ) (eq : m+1 = q+x j) (a : ι) :
    (m : ℝ)*P.v a 0 ≤ value (P.v a) (P.loaded q X x a) ∧
    (m : ℝ)*P.v a 0 + P.v a 1 ≤ value (P.v a) (P.loaded q X x a) + P.v a 0 := by
  have last := ((D.last j pos).2 a).1
  rw [bill,(H.ordinaryF f).2] at last
  have ce : (m : ℝ) + 1 = (q : ℝ) + x j := by exact_mod_cast eq
  have le : (m : ℝ) ≤ bill q t h X x a := by linarith
  rw [← (H.precise x).value_eq a,H.exact_value]
  constructor
  · exact mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg le (P.surplus_nn q t h a)) (P.pos a 0).le
  have pay : (m : ℝ) + P.R a ≤ bill q t h X x a + P.surplus q t h a + 1 := by
    linarith only [le,H.protect a]
  have hh := mul_le_mul_of_nonneg_right pay (P.pos a 0).le
  rw [add_mul,add_mul,one_mul,P.Rc] at hh
  exact (add_le_add le_rfl (le_max_right _ _)).trans hh

theorem delete_by_size (D : P.Run q t h X n x) (g : j ∉ P.G) (a : ι) (m : ℕ)
    (cap : size (P.loaded q X x a) ≤ m+1)
    (p : Good) (hp : 0 < P.loaded q X x a p) :
    value (P.v j) (erase (P.loaded q X x a) p) ≤ (m : ℝ)*P.v j 0 := by
  by_cases c : X a = none
  · rw [D.original a c] at hp ⊢
    have e : p = 2 := by by_contra u; simp [single,Ne.symm u] at hp
    rw [e,show erase (single 2) 2 = 0 by funext l; simp [erase],value_zero]
    exact mul_nonneg (Nat.cast_nonneg m) (P.pos j 0).le
  have pair : OnPair (P.loaded q X x a) 0 1 := by
    intro l ne na
    by_cases g' : a ∈ P.G <;>
      simp [loaded,padded,cargo,lot,c,parcel,g',Ne.symm ne,Ne.symm na]
  have del := congrArg size (erased_plus _ _ hp)
  rw [size_add,size_single] at del
  have le : size (erase (P.loaded q X x a) p) ≤ m := by omega
  have two := onPair_sub pair (single p)
  rw [erase,pair_size H.hit.n.ab two] at le
  rw [erase,pair_value _ H.hit.n.ab two]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.other j g)
    (Nat.cast_nonneg _))) ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (P.pos j 0).le
  exact_mod_cast le

theorem phantom (D : P.Run q t h X (n+1) x) (hr : r = 1)
    (nt : q*(P.Gᶜ \ owners X).card + n = P.s 0) : Solvable P.v P.s := by
  obtain ⟨b,f,pos,cap⟩ := H.maxF D
  obtain ⟨g,_⟩ := Finset.mem_sdiff.mp f
  let m := q + x b - 1
  have eq : m+1 = q + x b := by dsimp [m]; omega
  let Y := P.loaded q X x
  let w := parcel m 0 + single 1
  have base : Y b = parcel (m+1) 0 := by
    dsimp only [Y,loaded,padded]
    rw [(H.ordinaryF f).1,eq]
    funext p
    by_cases e : (0 : Good) = p <;> simp [parcel,e]
  refine ⟨Function.update Y b w,?_,?_⟩
  · obtain ⟨a,bb,c⟩ := H.supplies D
    change supply Y 0 = _ at a
    change supply Y 1 + r = _ at bb
    change supply Y 2 = _ at c
    unfold Complete
    funext p
    have e := congrFun (supply_change Y b w) p
    rw [base] at e
    rcases H.hit.n.cover p with rfl|rfl|rfl <;> simp [w,parcel,single] at e ⊢ <;> omega
  · intro a u p hp
    by_cases e : a = b
    · subst a
      rw [Function.update_self]
      by_cases v : u = b
      · subst u
        rw [Function.update_self] at hp ⊢
        have l := value_erase (P.v b) w p hp
        linarith only [l,P.pos b p]
      rw [Function.update_of_ne v] at hp ⊢
      rw [show value (P.v b) w = (m : ℝ)*P.v b 0 + P.v b 1 by
        unfold w; rw [value_add,value_parcel,value_single]]
      exact (H.delete_by_size D (Finset.mem_compl.mp g) u m (by rw [eq]; exact cap u) p hp).trans
        (le_add_of_nonneg_right (P.pos b 1).le)
    rw [Function.update_of_ne e]
    by_cases v : u = b
    · subst u
      rw [Function.update_self] at hp ⊢
      obtain ⟨guard,mix⟩ := H.price_guard D f pos m eq a
      change (m : ℝ)*_ ≤ value (P.v a) (Y a) at guard
      change (m : ℝ)*_ + _ ≤ value (P.v a) (Y a) + _ at mix
      have del := value_erase (P.v a) w p hp
      unfold w at del
      rw [value_add,value_parcel,value_single] at del
      unfold w
      rcases H.hit.n.cover p with rfl|rfl|rfl
      · linarith only [mix,del]
      · linarith only [guard,del]
      · simp [w,parcel,single] at hp
    rw [Function.update_of_ne v] at hp ⊢
    exact (H.precise x).transfer D.fair a u p hp

end Book
end EFX.Board
