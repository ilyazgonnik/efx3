import EFX.SelectionStocks
import EFX.TintDiscount
import EFX.Active
import EFX.ActiveEnd
import EFX.MinimalFinish

/-! Eliminate the affordable original menu and the last partial layer using
the actual premium menus and the minimal-bid completion. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}

namespace Selection

def Residual (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (r : ℕ) (a : ℝ) : Prop :=
  (∃ l w b m, Second P q t h X r a l w b m) ∨
  (∃ l w b e, Spread P q t h X r a l w b e) ∨
  ∃ l w m, Transfer P q t h X r a l w m ∧
    target h (P.bidD q t h w) ≤ P.bidH q t h (w-1)

theorem Paid.solve (D : Paid P q t h X r l R)
    (L : P.Ladder q t h X i j r a p d) (reg : P.Regular q t h) : Solvable P.v P.s := by
  by_contra no
  have large : P.originalCost q t h X ≤ P.s 0 := (Nat.le_add_right _ _).trans D.pay
  have high := high_width L reg large no
  obtain ⟨_,_,_,_,T⟩ := L.toEvent.active_account L.plain_support
    (by simpa using high.le) (by simpa using reg.separated) (by simpa using reg.distinct) R D.small
  apply no
  apply T.solvable L.toEvent L.plain_support D.stock
  have weak := T.weak
  rw [original_cost] at weak
  exact (Nat.add_le_add_right weak _).trans D.pay

theorem Step.solve (D : Step P q t h X r α l n y b)
    (L : P.Ladder q t h X i j r a p d) (M : Mode P q t h X i j r α)
    (price : α=a ∨ α=0) (high : (q : ℝ)+1 ≤ h+α)
    (reg : P.Regular q t h) (peak : P.Peak q t h r (a+p)) (grid : P.Grid) :
    Solvable P.v P.s := by
  have good : (∀ b ∈ P.G, P.shift q (h+α) b ≠ 0) ∧ (∀ b ∈ P.G, P.R b ≠ t+α) := by
    rcases price with eq|eq
    · rw [eq]
      exact L.shift_regular peak grid
    rw [eq,add_zero,add_zero]
    exact ⟨reg.separated,reg.distinct⟩
  obtain ⟨_,_,_,_,A,sum,weak⟩ := L.toEvent.active M.support high good.1 good.2 b D.small
  exact Minimal.solve L.toEvent A M.support.disc D.pos D.yp D.lower D.upper D.bound D.stock
    D.bp sum ((Nat.add_le_add_right weak _).trans D.pay)

theorem frontier (L : P.Ladder q t h X i j r a p d) (lo : L.endA < P.s 0)
    (reg : P.Regular q t h) (peak : P.Peak q t h r (a+p)) (grid : P.Grid)
    (no : ¬ Solvable P.v P.s) :
    (P.s 0 < P.originalCost q t h X ∧ h+a < (q : ℝ)+1) ∨
    ∃ α : ℝ, ((α=a ∧ P.s 0 < P.originalCost q t h X) ∨
      (α=0 ∧ P.originalCost q t h X ≤ P.s 0)) ∧
      (q : ℝ)+1 ≤ h+α ∧ Mode P q t h X i j r α ∧ Residual P q t h X r α := by
  rcases select L lo reg no with narrow|⟨α,choice,high,M,exit⟩
  · exact Or.inl narrow
  refine Or.inr ⟨α,choice,high,M,?_⟩
  rcases exit with ⟨l,R,D⟩|⟨l,n,y,b,D⟩|rest
  · exact (no (D.solve L reg)).elim
  · have price : α=a ∨ α=0 := choice.imp And.left And.left
    exact (no (D.solve L M price high reg peak grid)).elim
  exact rest

end Selection
end EFX.Board
