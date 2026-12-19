import EFX.IntegerCrossStart
import EFX.IntegerCrossBid
import EFX.IntegerCrossFlow

noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense IntegerCross
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j u x : ι}
variable {W V : Finset ι}

namespace CrossF

variable {z n k l y s : ℕ} {d : ι} {Y : Allocation ι} {Z : Finset ι}

variable (T : Plan P q t h X a n z y) (E : P.Event q t h X i j r)
variable (G : IntegerCrossG P q t h X a Y s k)
variable (A : Roster P q t h X a d Z)
variable (H : Support P q t h X a)
variable (win : (y:ℝ)*P.rho d - P.surplus q t h d = P.bidH q t h y)

theorem inside (g : u ∈ P.G) : beginAt P Y Z d h n y u = Y u := if_pos g

theorem cpaid (f : u ∉ P.G) (c : u ∈ Z) :
    beginAt P Y Z d h n y u = title := by simp [beginAt,f,c]

theorem payer (f : u ∉ P.G) (no : u ∉ Z) (ne : u ≠ d) :
    beginAt P Y Z d h n y u = ab ⌈h⌉₊ 0 := by simp [beginAt,f,no,ne]

include A in
theorem bid : beginAt P Y Z d h n y d = ab (⌈h⌉₊-n) y := by
  simp [beginAt,A.outside,A.openD]

include G T A win in
theorem own (u : ι) : h + net P q t h X a u ≤
    BidFirst.bill P u (beginAt P Y Z d h n y u) := by
  by_cases g : u ∈ P.G
  · rw [inside g]; exact G.own u g
  by_cases c : u ∈ Z
  · rw [cpaid g c,bill_title,A.entitled u c]; linarith
  by_cases e : u = d
  · subst u
    rw [bid A,ab_bill,Nat.cast_sub T.room,netF _ _ _ _ _ g]
    have l := T.floor
    rw [target] at l
    linarith only [l,win]
  rw [payer g c e,ab_bill,A.free u g c e]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  exact Nat.le_ceil h

include E H T G A in
theorem outside (u : ι) (o : u ∉ P.Gᶜ \ Z) (B : Bundle)
    (sh : Shape ⌈h⌉₊ n y (z-y) B) :
    Safe P u (BidFirst.bill P u (beginAt P Y Z d h n y u)) B := by
  have bills (x j : ℕ) (l : (x:ℝ) + j*P.rho u ≤ h + net P q t h X a u + 1) :
      Safe P u (BidFirst.bill P u (beginAt P Y Z d h n y u)) (ab x j) := by
    by_cases g : u ∈ P.G
    · rw [inside g]
      apply Safe.mono _ (G.own u g)
      exact ab_safe (fun _ => l) (by linarith only [l,rhoG g])
    have c : u ∈ Z := Classical.byContradiction (fun no =>
      o (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr g,no⟩))
    rw [cpaid g c,bill_title,← A.entitled u c]
    exact ab_safe (fun _ => by linarith only [l]) (by linarith only [l,P.rho_pos u])
  rcases sh with ⟨j,le,rfl⟩|⟨j,le,rfl⟩
  · have jz : j ≤ z := by have := T.fit; omega
    apply bills
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show (j:ℝ) ≤ z by exact_mod_cast jz) (P.rho_pos u).le))
    by_cases g : u ∈ P.G
    · exact T.billG g
    · exact T.billC E g
  · apply bills
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show (j:ℝ) ≤ ↑(z-y : ℕ) by exact_mod_cast le) (P.rho_pos u).le))
    by_cases g : u ∈ P.G
    · exact T.pureG E H g
    · exact T.pureC E g

include A in
theorem start_shape (u : ι) (f : u ∈ P.Gᶜ \ Z) :
    Shape ⌈h⌉₊ n y 0 (beginAt P Y Z d h n y u) := by
  obtain ⟨f,c⟩ := Finset.mem_sdiff.mp f
  by_cases e : u = d
  · subst u
    exact Or.inl ⟨y,by omega,bid A⟩
  exact Or.inr ⟨0,le_rfl,payer (Finset.mem_compl.mp f) c e⟩

include E H T G A win in
theorem safe (u x : ι) :
    Safe P u (BidFirst.bill P u (beginAt P Y Z d h n y u)) (beginAt P Y Z d h n y x) := by
  have paid := own T G A win u
  by_cases gx : x ∈ P.G
  · rw [inside gx]
    by_cases g : u ∈ P.G
    · rw [inside g]
      exact G.guard u g x gx
    · exact (G.outer u g x gx).mono paid
  by_cases c : x ∈ Z
  · rw [cpaid gx c]
    exact (safe_title E H u).mono paid
  by_cases e : x = d
  · subst x
    by_cases out : u ∉ P.Gᶜ \ Z
    · exact outside T E G A H u out _ (Or.inl ⟨y,by omega,bid A⟩)
    obtain ⟨f,no⟩ := Finset.mem_sdiff.mp (not_not.mp out)
    have ug := Finset.mem_compl.mp f
    by_cases same : u = d
    · subst u
      rw [bid A,ab_bill]
      exact ab_safe (fun _ => by linarith) (by linarith only [P.rho_pos d])
    rw [bid A]
    by_cases yp : 0 < y
    · rw [payer ug no same,ab_bill,Nat.cast_zero,zero_mul,add_zero]
      have val := E.bidH_ge (y-1) ug
      have zero := A.free u ug no same
      rw [netF _ _ _ _ _ ug] at zero
      rw [Nat.cast_sub (show 1 ≤ y by omega),Nat.cast_one,zero] at val
      apply ab_safe
      · intro _
        rw [Nat.cast_sub T.room]
        linarith only [val,T.prev yp,rhoF ug]
      · rw [Nat.cast_sub T.room]
        linarith only [val,T.prev yp]
    rw [Nat.eq_zero_of_not_pos yp]
    apply a_safe
    have l : (↑(⌈h⌉₊-n : ℕ) : ℝ) ≤ ↑⌈h⌉₊ := by exact_mod_cast Nat.sub_le ⌈h⌉₊ n
    rw [Nat.eq_zero_of_not_pos yp] at paid
    linarith only [l,ceilGap E,H.nn u,paid]
  rw [payer gx c e]
  apply a_safe
  linarith only [ceilGap E,H.nn u,paid]

end CrossF
end EFX.Board.Selection
