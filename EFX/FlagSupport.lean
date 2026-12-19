import EFX.FlagData
import EFX.FlagChoice

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

theorem Book.active_choice [Nonempty ι] (H : P.Book q t h X r) (_high : (q:ℝ)+1 ≤ h)
    (reg : ∀ b ∈ P.G, P.shift q h b ≠ 0) (ne : ∀ b ∈ P.G, P.R b ≠ t)
    (hard : h-q < t) {N : Finset ι} (active : N = P.G.filter (fun b => h-q < P.R b))
    {z : ℕ} (small : z < N.card) :
    (∃ W C p y, Quota.Priced N (fun b => P.R b - (h-q)) (P.shift q h) W C p y ∧
      W.card = (uppers X).card + z ∧ C.card = (N ∩ owners X).card ∧ y ≤ p ∧
      (uppers X).card ≤ (W \ C).card ∧ p-y ≤ t-(h-q)) ∨
    (∃ W O p y, Quota.Priced N (fun b => P.R b - (h-q))
      (fun b => P.R b - (h-q) - P.shift q h b) W O p y ∧
      W.card + (N \ (N ∩ owners X)).card = (uppers X).card + z ∧
      O.card = (N \ (N ∩ owners X)).card ∧ y ≤ p) := by
  obtain ⟨st,ut,rt,tt,high,low,upp⟩ := H.flag_data reg ne hard active
  exact Quota.flag_choice_strong st ut rt tt high low upp small

end EFX.Board
