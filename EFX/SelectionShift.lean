import EFX.SelectionData

/-! Choose the last affordable shift and retain the stronger G estimate on
all offers immediately preceding a full layer. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}

namespace Selection

variable (M : Mode P q t h X i j r a)
include M

theorem Mode.gpos : 0 < P.G.card := Finset.card_pos.mpr ⟨i,M.inside⟩

theorem Mode.middle_control (room : w + P.G.card ≤ r) :
    controls P q t h X a (w+1) := by
  have gp := M.gpos
  refine M.first _ (by omega) ?_
  by_cases many : 1 < P.G.card
  · exact Or.inl (by omega)
  right; right
  rintro ⟨v,g,low⟩
  have eq : i = v := Finset.card_le_one.mp (le_of_not_gt many) i M.inside v g
  rw [← eq,M.winner] at low
  contradiction

theorem Mode.last_shift (base : cost P q t h X a ≤ P.s 0 + P.bidD q t h r) :
    ∃ l R, Shift P q t h X r a l R := by
  let J := (Finset.range (r+1)).filter fun k =>
    k*P.G.card < r ∧ cost P q t h X a + k*P.Gᶜ.card ≤ P.s 0 + P.bidD q t h (r-k*P.G.card)
  have init : 0 ∈ J := by simp [J,M.pos,base]
  obtain ⟨l,hj,last⟩ := Finset.exists_max_image J id ⟨0,init⟩
  obtain ⟨_,small,aff⟩ := Finset.mem_filter.mp hj
  have gp := M.gpos
  refine ⟨l,r-l*P.G.card,Nat.sub_pos_of_lt small,(Nat.sub_add_cancel small.le).symm,aff,?_⟩
  intro many
  apply lt_of_not_ge
  intro paid
  have next : l+1 ∈ J := by
    have le : l ≤ l*P.G.card := Nat.le_mul_of_pos_right l gp
    apply Finset.mem_filter.mpr
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.sub_sub,← Nat.add_assoc]
    exact ⟨Finset.mem_range.mpr (by omega),by omega,paid⟩
  exact Nat.not_succ_le_self l (last _ next)

theorem Mode.between (S : Shift P q t h X r a l R) (large : P.G.card < R)
    (aff : cost P q t h X a + l*P.Gᶜ.card ≤ P.s 0 + P.bidD q t h (R-P.G.card))
    (left : P.s 0 < cost P q t h X a + l*P.Gᶜ.card →
      cost P q t h X a + l*P.Gᶜ.card + P.s 2 < P.s 0 + R) :
    Between P q t h X r a l (R-P.G.card) := by
  have stock := S.stock
  exact ⟨Nat.sub_pos_of_lt large,by omega,M.middle_control (by omega),
    aff,S.stop large,by rwa [add_assoc (P.s 0),Nat.sub_add_cancel large.le]⟩

theorem Mode.control_shift (S : Shift P q t h X r a l R)
    (pos : P.s 0 < cost P q t h X a + l*P.Gᶜ.card) : controls P q t h X a R := by
  have stock := S.stock
  refine M.first _ (by omega) ?_
  by_cases p : l = 0
  · subst l
    exact Or.inr (Or.inl (by simpa using pos))
  have lt : 0 < l*P.G.card := Nat.mul_pos (by omega) M.gpos
  exact Or.inl (by omega)

theorem Mode.primary (S : Shift P q t h X r a l R) (no : ¬ Solvable P.v P.s) :
    Paid P q t h X r l R ∨ (∃ n y b, Partial P q t h X r a l n y b) ∨
      ∃ w, Between P q t h X r a l w := by
  have stock := S.stock
  by_cases paid : cost P q t h X a + l*P.Gᶜ.card ≤ P.s 0
  · by_cases small : R ≤ P.G.card
    · have zero := M.free (by omega)
      rw [zero,original_cost] at paid
      exact Or.inl ⟨S.pos,small,stock,paid⟩
    exact Or.inr (Or.inr ⟨_,M.between S (lt_of_not_ge small) (by omega) (by omega)⟩)
  have pos := lt_of_not_ge paid
  let n := cost P q t h X a + l*P.Gᶜ.card - P.s 0
  have np : 0 < n := Nat.sub_pos_of_lt pos
  have eq : P.s 0 + n = cost P q t h X a + l*P.Gᶜ.card := Nat.add_sub_of_le pos.le
  have bound := M.control_shift S pos
  have good : n ≤ P.bidD q t h R := by have := S.afford; omega
  obtain ⟨y,ny,yr,rise,prev,met⟩ := M.toEvent.bidD_choose np good
  have yp : 0 < y := np.trans_le ny
  have rem : P.s 2 < R-y := by
    by_contra lt
    apply no
    refine BidFirst.first M.toEvent M.support np S.pos (by omega) eq bound
      (M.toEvent.bidD_hit.mp good) ?_
    intro z _ hit
    have small : y ≤ z := by
      by_contra e
      have m := (M.toEvent.bidH_inc (show z ≤ y-1 by omega)).1
      exact prev.not_ge ((M.toEvent.bidH_reaches.mp hit).trans m)
    omega
  by_cases last : R-y ≤ P.G.card
  · have bnd : controls P q t h X a (y+(R-y)) := by rwa [Nat.add_sub_of_le yr]
    exact Or.inr (Or.inl ⟨n,y,R-y,np,yp,prev,met,bnd,by omega,rem,last,eq⟩)
  have reach := M.toEvent.bidD_mono (show y ≤ R-P.G.card by omega)
  exact Or.inr (Or.inr ⟨_,M.between S (by omega) (by omega) (by omega)⟩)

end Selection
end EFX.Board
