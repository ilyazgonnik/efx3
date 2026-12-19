import EFX.NarrowSlots
import EFX.NarrowFrame

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

def floor (L : P.Ladder q t h X i j r a p d) (u : ι) :=
  (if u ∈ P.G then h else (q : ℝ)) + L.net u

theorem floor_lower (L : P.Ladder q t h X i j r a p d) (u : ι) : (q : ℝ) ≤ floor L u := by
  unfold floor
  apply le_add_of_le_of_nonneg _ (L.net_nn u)
  split
  · exact L.hq
  exact le_rfl

theorem floor_B (L : P.Ladder q t h X i j r a p d) (u : ι) :
    (q : ℝ)*P.rho u ≤ floor L u := by
  have bd := L.paid u
  unfold floor
  split <;> linarith only [bd,L.disc,L.hq]

theorem G_safe (L : P.Ladder q t h X i j r a p d) (u : ι) :
    Safe P u (floor L u) (ab 0 (q+1)) := by
  apply ab_safe (by simp)
  rw [Nat.cast_zero,Nat.cast_add,Nat.cast_one]
  linarith only [floor_B L u]

theorem C_safe (D : Base L n R) (u : ι) :
    Safe P u (floor L u) (cb 0) := by
  have bd : P.K u ≤ h+L.net u := L.first_support.title u
  have step : h+L.net u ≤ floor L u + P.R u := by
    unfold floor
    split <;> linarith only [D.narrow,L.disc,P.one_R u]
  unfold Safe
  rw [cb_bill,Nat.cast_zero,zero_mul,zero_add]
  refine ⟨bd.trans step,?_⟩
  intro c m
  have e : c = 2 := by
    rcases BidFirst.labels.cover c with rfl|rfl|rfl
    · simp [cb,BidFirst.labels.fst] at m
    · simp [cb,BidFirst.labels.snd] at m
    rfl
  rw [e]
  simp only [BidFirst.row,show (2 : Good) ≠ 0 by decide,show (2 : Good) ≠ 1 by decide,if_false]
  exact le_add_of_nonneg_left ((Nat.cast_nonneg q).trans (floor_lower L u))

theorem short_safe (L : P.Ladder q t h X i j r a p d) (u : ι) :
    Safe P u (floor L u) (ab q 1) := by
  have bd : (q : ℝ)+P.rho u ≤ floor L u + 1 := by
    by_cases g : u ∈ P.G
    · linarith only [floor_B L u,mul_nonneg (sub_nonneg.mpr (rhoG g))
        (sub_nonneg.mpr L.toEvent.book.one)]
    linarith only [floor_lower L u,rhoF g]
  apply ab_safe
  · intro _; simpa using bd
  simpa using add_le_add_right (floor_lower L u) (P.rho u)

variable {Z V : Finset ι} {e : ℕ}
namespace Seats
variable (S : Seats L n R Z V b e z)
include S

theorem safe_other (u : ι) (ne : v ≠ b) :
    Safe P u (floor L u) (seat P q Z V b e z v) := by
  rw [seat]
  split
  · exact C_safe S.toBase _
  split
  · exact G_safe L _
  split
  · exact short_safe L _
  exact a_safe (by simpa using add_le_add_right (floor_lower L u) (1 : ℝ))

theorem paid_other (ne : u ≠ b) :
    floor L u ≤ BidFirst.bill P u (seat P q Z V b e z u) := by
  unfold floor
  by_cases g : u ∈ P.G
  · rw [if_pos g]; exact S.win _ g
  rw [if_neg g,seat]
  split
  · rename_i c
    have e : h + L.net u = P.K u := S.entitled _ c
    rw [cb_bill,Nat.cast_zero,zero_mul,zero_add]
    linarith only [e,L.hq]
  rename_i m
  have e : L.net u = 0 := S.free _ g m ne
  rw [e,add_zero]
  split <;> rw [ab_bill] <;> simp
  linarith only [P.rho_pos u]

theorem supplyB : supply (seat P q Z V b e z) 1 + (R-(z+V.card)) = P.s 1 := by
  rw [S.second,S.stockB]
  have := S.countB
  omega

omit S in
theorem titles (l : ι) (nz : 0 < seat P q Z V b e z l 2) : seat P q Z V b e z l = cb 0 := by
  unfold seat at nz ⊢
  split_ifs at nz ⊢ <;> first | rfl | simp [ab,BidFirst.labels.thd] at nz

end Seats

namespace Seats
variable {Z V J : Finset ι} {e : ℕ} {w : ι → ℝ}
variable (S : Seats L n R Z V b e z)
include S

theorem frame (live : J.Nonempty) (low : ∀ u, (q : ℝ)*P.rho u ≤ w u) :
    Frame P (seat P q Z V b e z) J w (R-(z+V.card)) := by
  have qp : 0 < (q : ℝ) := by exact_mod_cast L.toEvent.book.depth
  have le : (↑(R-(z+V.card)) : ℝ) ≤ q :=
    by exact_mod_cast (Nat.sub_le R (z+V.card)).trans S.toBase.boundR
  refine ⟨live,fun u => (mul_pos qp (P.rho_pos u)).trans_le (low u),
    fun u => (mul_le_mul_of_nonneg_right le (P.rho_pos _).le).trans (low u),
    S.first,S.supplyB,S.third,fun l => Seats.titles l⟩

omit S in
theorem done (guard : ∀ u, w u ≤ BidFirst.bill P u (seat P q Z V b e z u))
    (safe : ∀ u v, Safe P u (BidFirst.bill P u (seat P q Z V b e z u)) (seat P q Z V b e z v)) :
    State P (seat P q Z V b e z) J w (fun _ => 0) (Equiv.refl ι) := by
  constructor
  · simpa only [line_zero,Equiv.refl_apply] using guard
  · simpa only [line_zero,Equiv.refl_apply] using safe
  · exact fun l g => Seats.noA l g
  exact fun _ _ => rfl

end Seats

namespace Base
variable (D : Base L n R)
include D

theorem lowFinish (W : Weak P q t h n R) : Solvable P.v P.s := by
  obtain ⟨⟨b,f,reach⟩,below⟩ := W
  obtain ⟨Z,B⟩ := roster_exists L.toEvent a f
  have S : Seats L n R Z ∅ b n R := ⟨D,B,Finset.empty_subset _,by simp,by simp,D.positive⟩
  let Y := seat P q Z ∅ b n R
  have meets : (q : ℝ) + L.net b ≤ BidFirst.bill P b (Y b) := by
    rw [show Y b = _ from S.eqb,ab_bill,Nat.cast_sub (S.smallE.trans (Nat.le_succ _)),
      Nat.cast_succ,L.outside_net f]
    linarith only [reach]
  have other (l : ι) (ne : l ≠ b) : h+L.net l ≤ BidFirst.bill P l (Y l) := by
    by_cases g : l ∈ P.G
    · exact S.win _ g
    by_cases c : l ∈ Z
    · have eq : h + L.net l = P.K l := B.entitled _ c
      simp [Y,seat,c,cb_bill,eq]
    have eq : L.net l = 0 := B.free _ g c ne
    simp [Y,seat,c,g,ne,eq,ab_bill]
    linarith only [D.narrow,L.disc]
  have low (l : ι) : floor L l ≤ BidFirst.bill P l (Y l) := by
    by_cases e : l = b
    · subst l; simpa [floor,f] using meets
    exact S.paid_other e
  have strict (l : ι) (g : l ∉ P.G) :
      (R : ℝ)*P.rho l < target h n + L.net l := by
    rw [L.outside_net g]
    exact lt_of_not_ge (fun e => below ⟨_,g,e⟩)
  refine close (Y := Y) (l := 0) (by simpa using S.first) ?_ S.third ?_
  · have x := S.supplyB; simpa using x
  intro l k
  by_cases ne : k = b
  · subst k
    rw [show Y b = _ from S.eqb]
    by_cases lb : l = b
    · subst l
      rw [show Y b = _ from S.eqb,ab_bill]
      exact ab_safe (fun _ => le_add_of_nonneg_right zero_le_one)
        (le_add_of_nonneg_right (P.rho_pos b).le)
    apply Safe.mono _ (other l lb)
    have e := targetEq (n := n) (h := h) (by rw [D.ceiling]; exact S.smallE.trans (Nat.le_succ _))
    rw [D.ceiling] at e
    by_cases g : l ∈ P.G
    · obtain ⟨w,wf,k⟩ := L.first_controls D.bound
      have d := k l g
      rw [mixedBid,P.outside wf] at d
      have z := strict w wf
      rw [L.outside_net wf] at z
      change (R : ℝ)*P.rho l - L.net l ≤ _ at d
      apply ab_safe <;> intros <;> linarith only [e,d,z,P.rho_pos w,rhoG g]
    apply ab_safe <;> intros <;> linarith only [e,strict l g,P.rho_pos l]
  exact (S.safe_other l ne).mono (low l)

end Base

end EFX.Board.Narrow
