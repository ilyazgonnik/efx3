import EFX.TransferData

/-! The distinguished F position at the first attainable bid depth.
The definition allows zero depth, including a zero bid. -/
noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Z A B : Finset ι} {Y : Allocation ι}

structure Probe (P : Board ι) (q : ℕ) (t h : ℝ) (w y : ℕ) (d : ι) : Prop where
  donor : d ∉ P.G
  small : y ≤ w
  order : P.bidD q t h w ≤ y
  price : target h (P.bidD q t h w) ≤ P.bidH q t h y
  wins : P.bidH q t h y = (y : ℝ)*P.rho d - P.surplus q t h d
  prev : 0 < y → P.bidH q t h (y-1) < target h (P.bidD q t h w)

theorem choose (E : P.Event q t h X i j r) (w : ℕ) :
    ∃ y d, Probe P q t h w y d := by
  rcases Nat.eq_zero_or_pos (P.bidD q t h w) with z|pos
  · obtain ⟨d,f,eq⟩ := E.bidH_attained 0
    refine ⟨0,d,f,Nat.zero_le _,z.le,?_,eq.symm,by omega⟩
    rw [z,E.bidH_zero,target,Nat.cast_zero,add_zero]
    exact sub_nonpos.mpr (Nat.le_ceil h)
  obtain ⟨y,dy,yw,_,prev,met⟩ := E.bidD_choose pos le_rfl
  obtain ⟨d,f,eq⟩ := E.bidH_attained y
  exact ⟨y,d,f,yw,dy,met,eq.symm,fun _ => prev⟩

def pair (x z : ℕ) := triple 0 1 2 x z 1

def slot (h : ℝ) (n y : ℕ) (d : ι) (Z A B : Finset ι) (u : ι) :=
  if u ∈ Z then pair (flag A u) (flag B u)
  else if u = d then ab (⌈h⌉₊ - n) y else ab ⌈h⌉₊ 0

structure Seats (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (d : ι) (Z A B : Finset ι) : Prop extends Roster P q t h X a d Z where
  left : A ⊆ P.Gᶜ ∩ Z
  right : B ⊆ P.Gᶜ ∩ Z
  split : Disjoint A B

theorem choose_seats (E : P.Event q t h X i j r) (a : ℝ) (f : d ∉ P.G)
    (room : b + c ≤ (P.Gᶜ ∩ owners X).card) :
    ∃ Z A B, Seats P q t h X a d Z A B ∧ A.card = b ∧ B.card = c := by
  obtain ⟨Z,T⟩ := roster_exists E a f
  have eq : (P.Gᶜ ∩ Z).card = (P.Gᶜ ∩ owners X).card := by
    have a := Finset.card_sdiff_add_card_inter P.Gᶜ Z
    rw [T.count] at a
    have b := Finset.card_sdiff_add_card_inter P.Gᶜ (owners X)
    omega
  obtain ⟨A,_,u,v⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _)
    (by simp) (show b ≤ (P.Gᶜ ∩ Z).card by omega)
  obtain ⟨B,_,s,t⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _)
    (by simp) (show c ≤ ((P.Gᶜ ∩ Z) \ A).card by
      rw [Finset.card_sdiff_of_subset u]; omega)
  exact ⟨Z,A,B,⟨T,u,fun _ z => (Finset.mem_sdiff.mp (s z)).1,
    Finset.disjoint_left.mpr fun _ x z => (Finset.mem_sdiff.mp (s z)).2 x⟩,v,t⟩

end EFX.Board.Selection.Excess
