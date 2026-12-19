import EFX.PromoteRecover

/-! If promotions absorb all lower F positions, the reduced bid can be
reached directly, left entirely with a maximizing bidder, or returned to a
full G layer. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e k saved : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {V : Finset ι}

namespace After


def PositiveExit (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (w b m : ℕ) : Prop :=
  (∃ n y : ℕ, n+(promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊=b+1+m ∧ 0<n ∧ n ≤ y ∧ y+(promote P q h X a).card ≤ w ∧
    P.bidH q t h (y-1) < target h n ∧ target h n ≤ P.bidH q t h y ∧
    w ≤ y+P.s 2+(uppers X).card+2*(promote P q h X a).card) ∨
  ((promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊=m ∧ (promote P q h X a).card<w ∧ (b:ℝ) ≤ P.bidH q t h (w-(promote P q h X a).card) ∧
    P.bidH q t h (w-(promote P q h X a).card) < target h (b+1))

theorem close_low (L : Frame P q t h X i j r a l w b m)
    (M : Mode P q t h X i j r a)
    (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t) (above : (q:ℝ)<h)
    (choice : a=0 ∨ P.s 0 < P.originalCost q t h X)
    (low : a=0 ∨ ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ (w:ℝ)-a + BidFirst.net P q t h X a u)
    (sel : Selected P q t h X a b d z) (depth : b < z) (left : z+m+P.s 2 < w)
    (bp : 0 < (promote P q h X a).card) (wide : 2 ≤ ⌈h-((q:ℝ)-a)⌉₊) (paid : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ < (P.Gᶜ ∩ owners X).card)
    (small : w ≤ P.G.card → w < b+1+m+(P.G ∩ owners X).card+(uppers X).card)
    (fail : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ + P.bidD q t h (w-(promote P q h X a).card) < b+1+m+(P.Gᶜ ∩ owners X).card)
    (spent : m ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊) (no : ¬Solvable P.v P.s) :
    PositiveExit P q t h X a w b m ∨
    ∃ z x : ℕ, (q:ℝ)+1 < h ∧ r=z+l*P.G.card+(promote P q h X a).card ∧ (P.G ∩ owners X).card ≤ z ∧
      z+x ≤ P.s 2+(uppers X).card+(promote P q h X a).card ∧ P.s 0+(promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ = BidFirst.cost P q t h X a + l*P.Gᶜ.card + x := by
  have E := M.toEvent
  have eq := L.S.pay
  have stock := L.S.stock
  have cnt := partsC E
  have mul := Nat.mul_le_mul_left (promote P q h X a).card wide
  have tw : (promote P q h X a).card < w := by omega
  have close := recover L M high bare above choice low bp paid small fail
  rcases le_or_gt (b+1+m) ((promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊) with neg|pos
  · have budget : BidFirst.cost P q t h X a ≤ P.s 0 + (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ := by omega
    have width := replacement_width E above no budget
    have cap : w+(promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ ≤ b+1+m+P.s 2+(uppers X).card+2*(promote P q h X a).card := by
      apply le_of_not_gt
      intro bad
      exact no (close bad (Or.inl neg))
    exact Or.inr ⟨w-(promote P q h X a).card,(promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊-(b+1+m),width,by omega,by omega,by omega,by omega⟩
  left
  let n := b+1+m-(promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊
  have nn : 0 < n := Nat.sub_pos_of_lt pos
  have nt : n+(promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ = b+1+m := Nat.sub_add_cancel pos.le
  rcases le_or_gt n (P.bidD q t h (w-(promote P q h X a).card)) with hit|miss
  · obtain ⟨y,ny,cap,cut,prev,met⟩ := E.bidD_choose nn hit
    refine Or.inl ⟨n,y,nt,nn,ny,by omega,prev,met,?_⟩
    apply le_of_not_gt
    intro over
    exact no (close (by omega) (Or.inr ⟨y,0,by omega,by omega,Or.inl rfl⟩))
  have zn := (L.fund bp wide sel depth left fail).2
  have win : reaches P q t h b z :=
    ⟨d,sel.donor,by simpa [netF q t h X a sel.donor] using sel.meets⟩
  have top := (E.bidH_reaches.mp win).trans (E.bidH_inc zn.le).1
  have after : b ≤ P.bidD q t h (w-(promote P q h X a).card) := by
    apply E.bidD_ge.mpr
    rw [target]
    linarith only [top,Nat.le_ceil h]
  have same : n = b+1 := by omega
  rw [same] at miss
  exact Or.inr ⟨by omega,tw,top,lt_of_not_ge (fun cap => miss.not_ge (E.bidD_ge.mpr cap))⟩

end After
end EFX.Board.Selection
