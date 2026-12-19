import EFX.NarrowInit

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

namespace Base
variable (D : Base L n R)
include D

theorem second_cost {x y : ℕ} (g : u ∈ P.G)
    (cap : x + y ≤ q + r - (L.height+1))
    (total : y < r) :
    (x : ℝ)+y*P.rho u ≤ floor L u + 1 := by
  rw [floor,if_pos g]
  have full := L.G g
  have dep : (x : ℝ)+y+(L.height+1) ≤ (q : ℝ)+r := by
    have b := L.bounds.1
    have hgt : L.height ≤ r := by
      exact_mod_cast b.trans (mul_le_of_le_one_right (Nat.cast_nonneg r) L.gone)
    have hr : L.height+1 ≤ q+r := by have := L.toEvent.book.depth; omega
    exact_mod_cast (show x+y+(L.height+1) ≤ q+r by omega)
  have drop := mul_nonneg (sub_nonneg.mpr (show (y : ℝ) ≤ r by exact_mod_cast total.le))
    (sub_nonneg.mpr (rhoG g))
  linarith only [dep,drop,full,L.p_eq,omega_lt L,D.lower]

theorem secondFinish (H : Second L n R) : Solvable P.v P.s := by
  obtain ⟨late,z,b,m,depth,sel,num,more,fit,room⟩ := H
  obtain ⟨Z,B⟩ := roster_exists L.toEvent a sel.donor
  have mx : m ≤ ((P.Gᶜ \ Z).erase b).card := by
    rw [Finset.card_erase_of_mem B.pos,B.count]
    unfold Ladder.fset at fit
    omega
  obtain ⟨V,_,sub,cV⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) mx
  have S : Seats L n R Z V b (L.height+1) z := ⟨D,B,sub,by omega,by omega,Nat.succ_pos _⟩
  let Y := seat P q Z V b (L.height+1) z
  have eq : (↑(q+1-(L.height+1)) : ℝ)+L.height = (q : ℝ) := by
    rw [Nat.cast_sub (S.smallE.trans (Nat.le_succ _)),Nat.cast_add,Nat.cast_one,
      Nat.cast_succ]; ring
  have paid (l : ι) : floor L l ≤ BidFirst.bill P l (Y l) := by
    by_cases lb : l = b
    · subst l
      rw [floor,if_neg sel.donor,show Y b = _ from S.eqb,ab_bill]
      have meet : (L.height : ℝ) + L.net b ≤ (z : ℝ)*P.rho b := sel.meets
      linarith only [meet,eq]
    exact S.paid_other lb
  have fair (l k : ι) : Safe P l (BidFirst.bill P l (Y l)) (Y k) := by
    apply Safe.mono _ (paid l)
    by_cases kb : k = b
    · subst k
      rw [show Y b = _ from S.eqb]
      apply (sel.safe _ l).mono
      change _ + L.net l ≤ floor L l
      rw [eq,floor]
      split <;> linarith only [L.hq]
    exact S.safe_other _ kb
  let T := R - (z+V.card)
  have frame : Frame P Y Finset.univ (floor L) T :=
    S.frame ⟨b,Finset.mem_univ _⟩ (floor_B L)
  refine frame.finish (Seats.done paid fair) ?_
  intro k π lt state normal
  obtain ⟨l,_,src⟩ := normal.2
  let c := π l
  have inc : k c < T := (Finset.single_le_sum (s := Finset.univ) (f := k)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans_lt lt
  have bdc : z+V.card+k c+1 ≤ r := by unfold T at inc; have := D.bound; omega
  by_cases zero : Y c 0 = 0
  · exact state.ready frame lt c (fun u => src _ (Finset.mem_univ _) (fun _ => zero))
      (fun nz => (nz.ne' zero).elim)
  apply state.append c
  intro u
  by_cases g : u ∈ P.G
  · apply Safe.mono _ (state.floor u)
    have qcost : BidFirst.bill P u (line Y k c)+P.rho u ≤ floor L u+1 := by
      rw [value_line]
      have base (x y : ℕ) (eqy : Y c = ab x y)
          (cap : x+(y+k c+1) ≤ q+r-(L.height+1)) (bound : y+k c+1 < r) :
          BidFirst.bill P u (Y c) + (k c : ℝ)*P.rho u + P.rho u ≤ floor L u+1 := by
        rw [eqy,ab_bill]
        have w := D.second_cost g cap bound
        rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at w
        linarith only [w]
      by_cases title : c ∈ Z
      · exact (zero (by simp [Y,seat,title,cb,BidFirst.labels.fst])).elim
      by_cases cg : c ∈ P.G
      · exact (zero (Seats.noA c cg)).elim
      by_cases cb' : c = b
      · have e := S.smallE
        exact base _ _ (by rw [cb']; exact S.eqb) (by omega) (by omega)
      by_cases usingV : c ∈ V
      · exact base q 1 (by simp [Y,seat,title,cg,cb',usingV]) (by omega) (by omega)
      exact base (q+1) 0 (by simp [Y,seat,title,cg,cb',usingV]) (by omega) (by omega)
    have nc : Y c 2 = 0 := by
      by_contra! bad
      have e : Y c = cb 0 := Seats.titles _ (Nat.pos_of_ne_zero bad)
      exact zero (by rw [e]; simp [cb,BidFirst.labels.fst])
    unfold Safe
    rw [plus_b]
    refine ⟨qcost.trans (add_le_add_left (P.one_R _) _),?_⟩
    intro g' count
    rcases BidFirst.labels.cover g' with rfl|rfl|rfl
    · exact qcost
    · simpa [BidFirst.row] using qcost.trans (add_le_add_left (rhoG g) (floor L u))
    simp [line,nc,single,parcel] at count
  have nc : Y c 2 = 0 := by
    by_contra! bad
    have e : Y c = cb 0 := Seats.titles _ (Nat.pos_of_ne_zero bad)
    exact zero (by rw [e]; simp [cb,BidFirst.labels.fst])
  exact source_step (Y := fun l => line Y k (π l)) g (by simp [line,nc,parcel])
    (src u (Finset.mem_univ _) (fun x => (g x).elim))

end Base

end EFX.Board.Narrow
