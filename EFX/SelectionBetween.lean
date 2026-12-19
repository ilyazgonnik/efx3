import EFX.SelectionData

/-! The missing integer between consecutive complete layers. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}

namespace Selection

theorem Between.classify (B : Between P q t h X r a l w) (E : P.Event q t h X i j r) :
    (∃ m, Transfer P q t h X r a l w m) ∨
    (∃ b e, Spread P q t h X r a l w b e) ∨
    ∃ b m, Second P q t h X r a (l+1) w b m := by
  let d := P.bidD q t h w
  let f := P.Gᶜ.card
  let A := cost P q t h X a + l*f
  let V := (P.Gᶜ ∩ owners X).card
  let s := (P.Gᶜ \ owners X).card
  have parts : s + V = f := Finset.card_sdiff_add_card_inter _ _
  have cap : A ≤ P.s 0 + d := B.afford
  have stop : P.s 0 + d < A + f := B.stop
  by_cases funded : P.s 0 + d ≤ A + V
  · let m := A + V - (P.s 0 + d)
    have room : m ≤ V := by unfold m; omega
    have pay : P.s 0 + m + d = A + V := by unfold m; omega
    exact Or.inl ⟨m,B,room,pay⟩
  right
  let e := P.s 0 + d - (A + V)
  have extra : 0 < e := Nat.sub_pos_of_lt (lt_of_not_ge funded)
  have room : e < s := by unfold e; omega
  have pay : P.s 0 + d = A + V + e := by unfold e; omega
  have prev := E.bidH_strict (show w-1 < w by have := B.pos; omega)
  by_cases fits : (d : ℝ) ≤ P.bidH q t h w
  · exact Or.inl ⟨d,e,B,Or.inl rfl,room,pay,fits,(prev.trans (E.bidD_upper w)).le⟩
  have dp : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
    apply fits
    rw [h0,Nat.cast_zero]
    exact E.bidH_nn w)
  obtain ⟨b,db⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
  have db' : d = b+1 := db
  have lo : target h (b+1) ≤ P.bidH q t h w := by rw [← db']; exact E.bidD_lower w
  by_cases cheap : P.bidH q t h (w-1) ≤ target h (b+1)
  · have price : (b : ℝ) ≤ P.bidH q t h w := by
      rw [target,Nat.cast_add,Nat.cast_one] at lo
      linarith only [lo,ceilGap E]
    have lowPay : P.s 0 + b = A + V + (e-1) := by omega
    exact Or.inl ⟨b,e-1,B,Or.inr db'.symm,Nat.lt_of_le_of_lt (Nat.sub_le _ _) room,lowPay,price,cheap⟩
  right
  have start := lt_of_not_ge cheap
  have many : 2 ≤ w := by
    by_contra bad
    rw [show w-1 = 0 by omega,E.bidH_zero,target,Nat.cast_add,Nat.cast_one] at start
    linarith only [start,ceilGap E,Nat.cast_nonneg b (α := ℝ)]
  have upper := prev.trans (lt_of_not_ge fits)
  rw [db',Nat.cast_add,Nat.cast_one] at upper
  let m := s-e
  have eq : P.s 0 + (b+1) + m = A + f := by unfold m; omega
  refine ⟨b,m,many,?_,B.bound.down (Nat.le_succ _),Nat.sub_pos_of_lt room,
    Nat.sub_lt (extra.trans room) extra,?_,start,upper⟩
  · rw [Nat.succ_mul]
    have := B.stock
    omega
  rw [Nat.succ_mul,← Nat.add_assoc (BidFirst.cost P q t h X a)]
  exact eq

end Selection
end EFX.Board
