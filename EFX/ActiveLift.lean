import EFX.ActiveMenu
import EFX.JumpMenu

/-! Shift the C value of the F rows with the C price. This lets the
same price selection run before and after discounting lower G positions. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z n l : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Active

def lift (P : Board ι) {a : ℝ} (ha : 0 ≤ a) : Board ι where
  v := fun u x => if x = 2 ∧ u ∉ P.G then P.v u 2 + a*P.v u 0 else P.v u x
  s := P.s
  G := P.G
  d := P.d
  pos := by
    intro u x
    dsimp only
    split
    · exact add_pos_of_pos_of_nonneg (P.pos u 2) (mul_nonneg ha (P.pos u 0).le)
    exact P.pos u x
  group := by intro u g; simpa using P.group u g
  other := by intro u f; simpa using P.other u f
  depth := P.depth
  copies := P.copies
  small := P.small

variable {u : ι} (ha : 0 ≤ a)

@[simp] theorem lift_R (P : Board ι) (u : ι) : (lift P ha).R u = P.R u := by
  simp [R,Dense.big,lift]

theorem lift_KG (g : u ∈ P.G) : (lift P ha).K u = P.K u := by
  simp [K,lift,g]

theorem lift_KF (f : u ∉ P.G) : (lift P ha).K u = P.K u + a := by
  simp [K,lift,f,add_div,mul_div_cancel_right₀ _ (P.pos u 0).ne']

theorem shifted (g : u ∈ P.G) :
    (lift P ha).shift q (h+a) u = P.shift q (h+a) u := by
  rw [shift,lift_KG ha g,lift_R,shift]

variable (E : P.Event q t h X i j r) (D : Support P q t h X a)
include E D

theorem lift_choice (u : ι) :
    (lift P D.disc).allowed q (t+a) (h+a) u (X u) := by
  have k := E.choice u
  have nn := D.disc
  by_cases g : u ∈ P.G
  · have sc (x : ℝ) : (lift P D.disc).score q x u =
        min (P.baseScore q u) (P.baseScore q u - P.R u + x) := by
      rw [score,baseScore,lift_R,lift_KG D.disc g,baseScore]
    rcases e : X u with _ | b
    · rw [e] at k
      have le := D.slack u g (by simp [e])
      rw [title_eq k,P.rho_in g] at le
      obtain ⟨_,v⟩ := le_min_iff.mp (show h ≤ P.score q t u from k)
      rw [allowed,sc]
      refine le_min ?_ (by linarith only [v])
      unfold baseScore
      linarith only [le]
    · rw [e] at k
      cases b
      · have ⟨v,b⟩ := k
        rw [allowed,sc,lift_R]
        refine ⟨min_le_iff.mpr ?_,by linarith⟩
        rw [P.base_active u b] at v
        exact Or.inl (by linarith)
      · have le := D.slack u g (by simp [e])
        rw [upper_eq k,P.rho_in g] at le
        obtain ⟨v,b,_⟩ := k
        rw [P.upper_active u b] at v
        rw [allowed,sc,lift_R]
        exact ⟨min_le_iff.mpr (Or.inr (by linarith only [v])),by linarith only [le],g⟩
  have f : u ∉ (lift P D.disc).G := g
  have s := P.score_out (q:=q) g E.premium
  have s' := (lift P D.disc).score_out (q:=q) (t:=t+a) f (by linarith only [E.premium,nn])
  rw [lift_KF D.disc g] at s'
  rcases e : X u with _ | b
  · rw [e,allowed,s] at k
    rw [allowed,s']
    exact add_le_add_right k _
  · rw [e] at k
    cases b
    · rw [allowed,s] at k
      rw [allowed,s',lift_R]
      exact ⟨add_le_add_right k.1 _,le_add_of_le_of_nonneg k.2 nn⟩
    exact (g k.2.2).elim

theorem lift_book : (lift P D.disc).Book q (t+a) (h+a) X r :=
  ⟨E.layer,le_add_of_le_of_nonneg E.premium D.disc,le_add_of_le_of_nonneg E.floor D.disc,
    lift_choice E D,E.copies,E.book.stock,E.book.depth,E.book.openF⟩

theorem lift_surplus (g : u ∈ P.G) :
    (lift P D.disc).surplus q (t+a) (h+a) u + a = net P q t h X a u := by
  have o := E.choice u
  have v := lift_choice E D u
  rcases e : X u with _ | b
  · rw [e] at o v
    simp [net,e,title_eq v,title_eq o,lift_KG D.disc g]
    ring
  · rw [e] at o v
    cases b
    · simp [net,e,g,lower_eq v,lower_eq o]
    · simp [net,e,upper_eq v,upper_eq o]
      ring

end Active
end EFX.Board
