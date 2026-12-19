import EFX.LongRules
import EFX.LongState

/-! Vacancies and protection of C positions in a partial G layer. -/
noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Y : Allocation ι} {A B : ι → ℕ}


namespace LongOffer
open Flow
variable (O : LongOffer P q t h X a w n A B Y)
variable (M : Mode P q t h X i j r a)
variable {p z : ℕ} {V : Allocation ι} {S : Finset ι}

def free (V : Allocation ι) := Finset.univ.filter fun u => V u 0 = 0

omit [DecidableEq ι] in
theorem free_card (V : Allocation ι) : (free V).card = ∑ u, bareCount V u := by
  simp [bareCount,free]

omit [Fintype ι] [DecidableEq ι] in
theorem choose_set (S T : Finset ι) (sub : T ⊆ S) (le : z ≤ S.card) :
    ∃ U, U ⊆ S ∧ U.card = z ∧ (U ⊆ T ∨ T ⊆ U) := by
  rcases le_total z T.card with l|l
  · obtain ⟨U,_,u,c⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) l
    exact ⟨U,u.trans sub,c,Or.inl u⟩
  obtain ⟨U,t,u,c⟩ := Finset.exists_subsuperset_card_eq sub l le
  exact ⟨U,u,c,Or.inr t⟩

variable (H : State P O.scheme k p V)
include O H

theorem gslot_eq (g : v ∈ P.G) : V v = Excess.gslot X A B k v := H.exactG _ g

theorem enough : P.G.card ≤ (free V).card := by
  rw [free_card]
  have count := O.count
  rw [← Finset.sum_add_sum_compl P.G] at count ⊢
  have le : (∑ u ∈ P.Gᶜ, bareCount Y u) ≤ ∑ u ∈ P.Gᶜ, bareCount V u := H.count
  apply count.trans
  apply Nat.add_le_add _ le
  apply Finset.sum_le_sum
  intro u g
  by_cases c : X u = none <;>
    simp [bareCount,O.gslot _ g,O.gslot_eq H g,Excess.gslot,c,
      ab,cb,BidFirst.labels.fst]

theorem free_set (le : z ≤ P.G.card) : ∃ S, S ⊆ free V ∧ S.card = z ∧
    (S ⊆ P.G ∩ owners X ∨ P.G ∩ owners X ⊆ S) := by
  apply choose_set _ _ _ (le.trans (O.enough H))
  intro v m
  obtain ⟨g,c⟩ := Finset.mem_inter.mp m
  simp [free,O.gslot_eq H g,Excess.gslot,(mem_owners X v).mp c,cb,BidFirst.labels.fst]

theorem one : 1 ≤ k := H.low

include M in
theorem slotF (f : v ∉ P.G) (free : V v 0 = 0) (size : w < q) (ql : q ≤ ⌈h⌉₊) :
    ∃ z ≤ k, V v = cb z := by
  have act : regularF h (P.bidD q t h w) w (n-p) (V v) ∨
      ∃ x y, x+y ≤ k ∧ V v = Excess.pair x y := H.active v f
  rcases act with reg|⟨x,y,le,e⟩
  · have mx : P.bidD q t h w ≤ w := M.toEvent.bidD_le w
    rcases reg with ⟨z,_,e⟩|⟨z,_,e⟩ <;>
      rw [e,ab,BidFirst.labels.fst] at free <;> omega
  have eq : x = 0 := by simpa [e,Excess.pair,BidFirst.labels.fst] using free
  subst x
  exact ⟨y,by omega,e⟩

include M

theorem shorter (lt : p < n) (pay : Pay P k V) (le : z ≤ k) (u : ι) :
    Safe P u (BidFirst.bill P u (V u)) (cb z + single 1) := by
  have b : k+1 ≤ q := H.toTime.next (O.policy M) lt
  have sm : (z : ℝ)+1 ≤ q := by exact_mod_cast (show z+1 ≤ q by omega)
  have inc := mul_le_mul_of_nonneg_right (show (z : ℝ) ≤ k by exact_mod_cast le) (P.rho_pos u).le
  by_cases g : u ∈ P.G
  · have s := (O.policy M).floorG _ _ H.toTime u g
    rw [H.exactG u g]
    exact cb_append (by linarith only [s.2,inc])
      ((mul_le_mul_of_nonneg_right sm (P.rho_pos u).le).trans s.1)
  apply cb_append (by linarith only [pay _ g,inc])
  have h := mul_le_mul_of_nonneg_left (rhoF g)
    (add_nonneg (Nat.cast_nonneg z (α:=ℝ)) zero_le_one)
  have up : (q : ℝ) ≤ BidFirst.bill P u (V u) := ((O.policy M).floorF u g).trans (H.paid u g)
  linarith only [sm,h,up]

theorem upper_paid (lt : p < n) (g : v ∈ P.G) (c : X v ≠ none) (zero : A v = 0)
    (all : P.G ∩ owners X ⊆ S) (u : ι) :
    Safe P u (BidFirst.bill P u (addB V S u)) (V v + single 1) := by
  have one := O.one H
  rw [O.gslot_eq H g,Excess.gslot,if_neg c,ab_step]
  by_cases ug : u ∈ P.G
  swap
  · have spent : (k-1)*P.G.card ≤ p := H.spent
    have a := O.bare k one (spent.trans_lt lt) u ug v g c zero
    rw [add_assoc]
    exact a.mono ((H.paid u ug).trans (step_bill _ _ _))
  have ready := O.ready v g c zero
  rw [zero,ready.1]
  apply ab_safe
  · simp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add]
  by_cases uc : X u = none
  · have m : u ∈ S := all (Finset.mem_inter.mpr ⟨ug,(mem_owners X u).mpr uc⟩)
    rw [addB,if_pos m,plus_b,O.gslot_eq H ug,Excess.gslot,if_pos uc,cb_bill]
    have pre := M.support.floor M.toEvent u
    rw [← P.rho_in ug,netTitle M.toEvent a uc] at pre
    linarith only [pre]
  have own : BidFirst.bill P u (V u) = BidFirst.bill P u (Y u)+((k:ℝ)-1)*P.rho u := by
    rw [H.exactG u ug,O.bill_k ug one]
  linarith only [own,ready.2 _ ug uc,step_bill V S u (P:=P)]

end LongOffer
end EFX.Board.Selection.Excess

