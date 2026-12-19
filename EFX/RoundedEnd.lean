import EFX.RoundedPlan

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a p : ℝ} {w l d : ι}

namespace RoundFill
variable {T : ι → Slot}

namespace Plan
variable (H : Plan P q t h X i j r m a w l T)
include H

theorem desk : Desk P q r h (m-a) ((q:ℝ)-a) l (post w l T) (fee P X a w l T)
    (P.funded q t h X a) := by
  refine ⟨H.pos,H.nz,H.own,H.paid,H.base,H.grid,H.chosen,?_,H.upperF⟩
  intro c
  have inside {u : ℕ} (pos : 0 < u) (shape : post w l T c = parcel u 1)
      (cost : ∀ b, (u:ℝ)*P.rho b ≤ fee P X a w l T c + P.funded q t h X a b)
      (b : ι) (g : b ∈ P.G) : Ask P (post w l T) (fee P X a w l T)
      (P.funded q t h X a) b c := by
    intro p hp
    rw [shape] at hp ⊢
    refine le_trans (P.payB b pos p hp) (add_le_add ?_ le_rfl)
    apply mul_le_mul_of_nonneg_right _ (P.pos b 0).le
    rw [← P.rho_in g]
    linarith only [cost b]
  by_cases cl : c = l
  · subst c
    right
    refine ⟨Or.inl rfl,inside H.pos H.chosen.2 ?_,r,le_rfl,H.chosen.2,?_⟩
    · intro b; rw [H.chosen.1]; exact H.bid b
    rw [H.chosen.1]; simp
  let u := Equiv.swap w l c
  have ne : u ≠ w := fun h => cl ((Equiv.swap w l).injective (h.trans (Equiv.swap_apply_right w l).symm))
  have price : fee P X a w l T c = (T u).cost - P.credit X a u := by
    change (T u).cost - (if u = w then a else P.credit X a u) = _
    rw [if_neg ne]
  by_cases low : P.lowerRole X u
  · have cg : c ∈ P.G := by
      by_cases cw : c = w
      · subst c; exact H.moveside cl
      have same : u = c := Equiv.swap_apply_of_ne_of_ne cw cl
      exact same ▸ low.1
    have shape : post w l T c = parcel q 1 := by
      change (T u).goods = _
      rw [H.basic u low]
    rw [credit,if_pos low,H.basic _ low] at price
    change fee P X a w l T c = (q:ℝ)-a at price
    right
    refine ⟨Or.inr cg,inside (H.pos.trans_le H.bound) shape ?_,q,H.bound,shape,?_⟩
    · intro b; rw [price]; exact H.paid b
    linarith only [price,H.mass]
  left
  intro b p hp
  have paid : P.surplus q t h b ≤ P.funded q t h X a b := by
    rw [funded,credit]
    apply le_add_of_nonneg_right
    split
    · exact H.nonneg
    exact le_rfl
  rw [price,credit,if_neg low,sub_zero]
  exact ((H.stable u ne).ask b p hp).trans (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl paid) (P.pos b 0).le) le_rfl)

theorem cost (b : ι) :
    due (fee P X a w l T) ((q:ℝ)-a) b ≤ ⌈(q:ℝ)-(T (Equiv.swap w l b)).cost⌉₊ := by
  have limit : (if Equiv.swap w l b = w then a else P.credit X a (Equiv.swap w l b)) ≤ a := by
    unfold credit
    split
    · exact le_rfl
    split
    · exact le_rfl
    exact H.nonneg
  apply Nat.ceil_mono
  dsimp only [fee]
  linarith only [limit]

theorem solve (budget : P.threshold q X m ≤ P.s 0) : Solvable P.v P.s := by
  letI : Nonempty ι := ⟨i⟩
  apply H.desk.solve
  · apply le_trans _ budget
    rw [← H.A,← deal_stock q w l T]
    apply Finset.sum_le_sum
    intro b _
    simp only [padded,post,Pi.add_apply,parcel,deal,Slot.load]
    exact Nat.add_le_add_left (H.cost b) _
  intro g ne
  have eq : supply (padded (post w l T) 0 (due (fee P X a w l T) ((q:ℝ)-a))) g =
      supply (deal q w l T) g := by
    apply Finset.sum_congr rfl
    intro b _
    simp [padded,post,parcel,Ne.symm ne,deal,Slot.load]
  rw [eq,deal_stock]
  rcases H.toEvent.book.hit.n.cover g with e|e|e
  · exact (ne e).elim
  · rw [e]; exact H.B
  rw [e]; exact H.C

end Plan
end RoundFill

/-- If an F row fails the integer lower-role bound, the adjusted
rounded-price menu already solves every stock from the ladder entry. -/
theorem Ladder.rounded (L : P.Ladder q t h X i j r a p d)
    (peak : P.Peak q t h r (a+p)) (start : L.start ≤ P.s 0)
    (u : ι) (f : u ∉ P.G) (no : ¬ Solvable P.v P.s) :
    (⌈h-((q:ℝ)-a)⌉₊:ℝ) - ((⌈h⌉₊:ℝ)-q) ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u := by
  by_contra! fail
  obtain ⟨α,w,l,S⟩ := RoundFill.select L peak f fail
  obtain ⟨T,D⟩ := RoundFill.scheme L.toEvent L.many S.out (a+p)
  have H : RoundFill.Plan P q t h X i j r (a+p) α w l T := ⟨S,D⟩
  exact no (H.solve (by rwa [← L.threshold_eq]))

end EFX.Board
