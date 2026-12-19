import EFX.ExcessAssign
import EFX.ExcessLong
import EFX.TransferPromoted

noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Z A B : Finset ι} {Y : Allocation ι}

variable {saved bonus : ℕ}

theorem short_funded (M : Mode P q t h X i j r a)
    (D : AdjustedFunded P q t h X r a saved bonus l w m)
    (cap : m+bonus ≤ (P.Gᶜ ∩ owners X).card + (positiveG P q t h X a).card)
    (gap : (positiveG P q t h X a).card < m+bonus)
    (room : bonus ≤ (positiveG P q t h X a).card)
    (high : (q:ℝ)+1 ≤ h+a)
    (rounded : ∀ v ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho v)+P.surplus q t h v)
    (probe : Probe P q t h w y d) (short : w-y ≤ min m (P.Gᶜ ∩ owners X).card)
    (layers : ∀ b, b + bonus ≤ (positiveG P q t h X a).card →
      ∃ Y, Adjusted P q t h X a saved bonus b Y) : Solvable P.v P.s := by
  have E := M.toEvent
  have W : Window P q t h X a w := ⟨D.bound,D.limit E⟩
  obtain ⟨c,k,Z,A,B,F,small,ac,bc,spare⟩ := assign E M.support D cap gap room high rounded probe short
  obtain ⟨Y,G⟩ := layers c small
  have own (u) (g : u ∈ P.G) : h+net P q t h X a u ≤ BidFirst.bill P u (Y u) :=
    by linarith only [rhoG g,G.own u g]
  have ext (u) (f : u ∉ P.G) : ∀ v ∈ P.G, Safe P u (BidFirst.bill P u (F.base u)) (Y v) := by
    refine G.outer u f _ (F.floor E W f) ?_
    intro lt
    obtain ⟨all,don⟩ := spare lt
    by_cases e : u = d
    · subst u
      rw [Frame.base,slot,if_neg F.openD,if_pos rfl]
      exact don
    rcases F.fixed f e all with fl|fl
    · exact (from_floor rounded f).trans fl
    exact (from_bonus M.support high f).trans fl
  have safe := (F.combined E M.support W own G.guard ext).2
  obtain ⟨sa,sb,sc⟩ := F.total (Y := Y) (extra := 0) E W D.pay D.stock ac bc
    (by have := G.A; omega) G.B G.C
  exact BidFirst.close sa sb sc safe

theorem short_adjusted (M : Mode P q t h X i j r a)
    (D : AdjustedTransfer P q t h X r a saved bonus l w m)
    (gap : (positiveG P q t h X a).card < m+bonus)
    (room : bonus ≤ (positiveG P q t h X a).card)
    (high : (q:ℝ)+1 ≤ h+a)
    (rounded : ∀ v ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho v)+P.surplus q t h v)
    (probe : Probe P q t h w y d) (short : w-y ≤ m)
    (layers : ∀ b, b + bonus ≤ (positiveG P q t h X a).card →
      ∃ Y, Adjusted P q t h X a saved bonus b Y) : Solvable P.v P.s := by
  exact short_funded M D.toAdjustedFunded (by have := D.cap; omega) gap room high rounded
    probe (by have := D.cap; omega) layers

theorem short_start (M : Mode P q t h X i j r a) (D : Transfer P q t h X r a l w m)
    (gap : (positiveG P q t h X a).card < m) (high : (q:ℝ)+1 ≤ h+a)
    (rounded : ∀ v ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho v)+P.surplus q t h v)
    (probe : Probe P q t h w y d) (short : w-y ≤ m) : Solvable P.v P.s := by
  refine short_adjusted M D.toAdjusted gap (Nat.zero_le _) high rounded probe short ?_
  intro b small
  obtain ⟨Y,G⟩ := makeLayer M.toEvent M.support high b small
  exact ⟨Y,G.toAdjusted⟩

end EFX.Board.Selection.Excess
