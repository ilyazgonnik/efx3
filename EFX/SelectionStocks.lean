import EFX.SelectionShift
import EFX.SelectionBetween
import EFX.SelectionPrep

/-! The stock-level alternatives. In the transfer case the price at w−1
already reaches the required threshold. Otherwise the minimal bid at w,
with exactly one full G layer remaining, is affordable. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}

namespace Selection

structure Step (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (r : ℕ) (a : ℝ) (l n y b : ℕ) : Prop where
  pos : 0 < n
  yp : 0 < y
  lower : P.bidH q t h (y-1) ≤ target h n
  upper : target h n ≤ P.bidH q t h y
  bound : controls P q t h X a (y+1)
  stock : r = y+l*P.G.card+b
  bp : 1 ≤ b
  small : b ≤ P.G.card
  pay : BidFirst.cost P q t h X a + l*P.Gᶜ.card ≤ P.s 0+n

theorem Partial.step (D : Partial P q t h X r a l n y b) :
    Step P q t h X r a l n y b := by
  have m : 1 ≤ b := by have := D.more; omega
  exact ⟨D.pos,D.yp,D.lower.le,D.upper,D.bound.down (by omega),D.stock,m,D.small,D.pay.ge⟩

theorem Between.step (D : Between P q t h X r a l w) (E : P.Event q t h X i j r)
    (lt : P.bidH q t h (w-1) < target h (P.bidD q t h w)) :
    Step P q t h X r a l (P.bidD q t h w) w P.G.card := by
  have pos : 0 < P.bidD q t h w := by
    by_contra bad
    rw [Nat.eq_zero_of_not_pos bad,target,Nat.cast_zero] at lt
    linarith only [lt,Nat.le_ceil h,E.bidH_nn (w-1)]
  exact ⟨pos,D.pos,lt.le,E.bidD_lower w,D.bound,by have := D.stock; omega,
    Finset.card_pos.mpr ⟨i,E.inside⟩,le_rfl,D.afford⟩

def Exit (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (r : ℕ) (a : ℝ) : Prop :=
  (∃ l R, Paid P q t h X r l R) ∨
  (∃ l n y b, Step P q t h X r a l n y b) ∨
  (∃ l w b m, Second P q t h X r a l w b m) ∨
  (∃ l w b e, Spread P q t h X r a l w b e) ∨
  ∃ l w m, Transfer P q t h X r a l w m ∧
    target h (P.bidD q t h w) ≤ P.bidH q t h (w-1)

theorem Mode.finish (M : Mode P q t h X i j r a)
    (base : BidFirst.cost P q t h X a ≤ P.s 0 + P.bidD q t h r)
    (no : ¬ Solvable P.v P.s) : Exit P q t h X r a := by
  obtain ⟨l,R,J⟩ := M.last_shift base
  rcases M.primary J no with paid|⟨n,y,b,N⟩|⟨w,W⟩
  · exact Or.inl ⟨l,R,paid⟩
  · exact Or.inr (Or.inl ⟨l,n,y,b,N.step⟩)
  right
  rcases le_or_gt (target h (P.bidD q t h w)) (P.bidH q t h (w-1)) with lo|lt
  · right
    rcases W.classify M.toEvent with ⟨m,T⟩|⟨b,e,S⟩|⟨b,m,D⟩
    · exact Or.inr (Or.inr ⟨l,w,m,T,lo⟩)
    · exact Or.inr (Or.inl ⟨l,w,b,e,S⟩)
    exact Or.inl ⟨l+1,w,b,m,D⟩
  exact Or.inl ⟨l,_,w,_,W.step M.toEvent lt⟩

theorem select (L : P.Ladder q t h X i j r a p d) (lo : L.endA < P.s 0)
    (reg : P.Regular q t h) (no : ¬ Solvable P.v P.s) :
    (P.s 0 < P.originalCost q t h X ∧ h+a < (q : ℝ)+1) ∨
    ∃ α : ℝ, ((α=a ∧ P.s 0 < P.originalCost q t h X) ∨
      (α=0 ∧ P.originalCost q t h X ≤ P.s 0)) ∧
      (q : ℝ)+1 ≤ h+α ∧ Mode P q t h X i j r α ∧ Exit P q t h X r α := by
  rcases lt_or_ge (P.s 0) (P.originalCost q t h X) with low|paid
  · rcases lt_or_ge (h+a) ((q : ℝ)+1) with narrow|wide
    · exact Or.inl ⟨low,narrow⟩
    have M := low_mode L low
    refine Or.inr ⟨a,Or.inl ⟨rfl,low⟩,wide,M,?_⟩
    rcases le_or_gt (BidFirst.cost P q t h X a) (P.s 0 + P.bidD q t h r) with base|miss
    · exact M.finish base no
    obtain ⟨b,m,D⟩ := unshifted_second L lo miss
    exact Or.inr (Or.inr (Or.inl ⟨0,r,b,m,D⟩))
  have M := high_mode L paid no
  refine Or.inr ⟨0,Or.inr ⟨rfl,paid⟩,by simpa using (high_width L reg paid no).le,M,?_⟩
  exact M.finish (by rw [original_cost]; omega) no

end Selection
end EFX.Board
