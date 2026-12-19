import EFX.ActiveEasy
import EFX.BonusSavings
import EFX.FlagSupport
import EFX.ActiveReturn

/-! Exact premium choice for a translated book. The selected prices and
surpluses are translated back only on G. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z n l : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

theorem Book.active_book (H : P.Book q t h X r) (high : (q : ℝ)+1 ≤ h)
    (reg : ∀ b ∈ P.G, P.shift q h b ≠ 0)
    (ne : ∀ b ∈ P.G, P.R b ≠ t) (z : ℕ) (small : z ≤ P.G.card) :
    ∃ B C π S, Active.Certificate P q t h X z B C π S := by
  letI : Nonempty ι := ⟨H.openF.choose⟩
  let N := P.G.filter (fun b => h-q < P.R b)
  by_cases easy : t ≤ h-q ∨ N.card ≤ z
  · exact Active.easy H small high easy
  push_neg at easy
  obtain ⟨hard,lt⟩ := easy
  rcases H.active_choice high reg ne hard (N := N) rfl lt with
    ⟨W,C,p,y,quota,wc,cc,py,many,low⟩ | ⟨W,O,p,y,quota,wc,cc,py⟩
  · obtain ⟨_,_,_,_,_,L,f,v,w,hp⟩ := Bonus.primary_plan H high hard (N := N) rfl
      quota wc cc py many
    exact ⟨_,_,_,_,L.certificate H hard f v w (hp low)⟩
  obtain ⟨_,_,_,_,_,L,f,v,w,hp⟩ := Bonus.secondary_plan H high hard (N := N) rfl
    quota wc cc py
  exact ⟨_,_,_,_,L.certificate H hard f v w hp⟩

theorem Event.active_account (E : P.Event q t h X i j r) (D : Support P q t h X a)
    (high : (q : ℝ)+1 ≤ h+a)
    (reg : ∀ b ∈ P.G, P.shift q (h+a) b ≠ 0)
    (ne : ∀ b ∈ P.G, P.R b ≠ t+a) (z : ℕ) (small : z ≤ P.G.card) :
    ∃ B C π S, Active.Account P q t h X a z B C π S := by
  have H := Active.lift_book E D
  obtain ⟨_,_,_,_,T⟩ := H.active_book high
    (fun b g => by rw [Active.shifted (P := P) D.disc g]; exact reg b g)
    (fun b g => by rw [Active.lift_R]; exact ne b g) z small
  exact ⟨_,_,_,_,Active.pull E D high T⟩

theorem Event.active (E : P.Event q t h X i j r) (D : Support P q t h X a)
    (high : (q : ℝ)+1 ≤ h+a)
    (reg : ∀ b ∈ P.G, P.shift q (h+a) b ≠ 0)
    (ne : ∀ b ∈ P.G, P.R b ≠ t+a) (z : ℕ) (small : z ≤ P.G.card) :
    ∃ B C π S, P.ActiveMenu q t h X a B C π S ∧
      (∑ k ∈ P.G, B k) = Jump.B P.G q X + z ∧
      P.activeCost h X π ≤ BidFirst.cost P q t h X a := by
  obtain ⟨_,_,_,_,A⟩ := E.active_account D high reg ne z small
  exact ⟨_,_,_,_,A.menu,A.sum,A.weak⟩

end EFX.Board
