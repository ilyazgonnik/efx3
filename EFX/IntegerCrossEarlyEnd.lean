import EFX.IntegerCrossEarly

noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense IntegerCross
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j u x : ι}
variable {W V : Finset ι}

namespace CrossG

theorem hard_savings (H : P.Book q t h X r) (one : (q:ℝ)+1 ≤ h)
    (hard : h-q < t)
    (reg : ∀ u ∈ P.G, P.shift q h u ≠ 0)
    (ne : ∀ u ∈ P.G, P.R u ≠ t)
    (small : w < (P.G.filter (fun i => h-q < P.R i)).card)
    (room : m + P.s 2 ≤ w)
    (cap : m ≤ (promote P q h X 0).card * ⌈h-(q:ℝ)⌉₊) :
    ∃ B C π S, Active.Certificate P q t h X w B C π S ∧
      Active.paid P h π + m ≤ Active.old P q t h X := by
  letI : Nonempty ι := ⟨H.openF.choose⟩
  rcases H.active_choice one reg ne hard rfl small with
    ⟨W,C,p,y,quota,wc,cc,py,many,low⟩ | ⟨W,O,p,y,quota,wc,cc,py⟩
  · obtain ⟨_,_,_,_,_,L,f,v,w',hp⟩ := Bonus.primary_plan H one hard rfl quota wc cc py many
    exact ⟨_,_,_,_,L.certificate H hard f v w' (hp low),savings H hard reg L f v w' room cap⟩
  obtain ⟨_,_,_,_,_,L,f,v,w',hp⟩ := Bonus.secondary_plan H one hard rfl quota wc cc py
  exact ⟨_,_,_,_,L.certificate H hard f v w' hp,savings H hard reg L f v w' room cap⟩

open Active
variable {l : ℕ}

theorem early (E : P.Event q t h X i j r) (D : Support P q t h X a)
    (one : (q:ℝ)+1 ≤ h+a)
    (reg : ∀ u ∈ P.G, P.shift q (h+a) u ≠ 0)
    (ne : ∀ u ∈ P.G, P.R u ≠ t+a)
    (step : (promote P q h X a).Nonempty)
    (small : w < (active P.G P.rho (h-((q:ℝ)-a))).card)
    (stock : r = w+l*P.G.card)
    (pay : P.s 0 + m = cost P q t h X a + l*P.Gᶜ.card)
    (room : m + P.s 2 ≤ w)
    (cap : m ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊) :
    Solvable P.v P.s := by
  have hard : h+a-q < t+a := by
    obtain ⟨u,hu⟩ := step
    obtain ⟨ul,high⟩ := Finset.mem_filter.mp hu
    obtain ⟨g,x⟩ := Finset.mem_filter.mp ul
    have choose := E.choice u
    rw [x] at choose
    linarith only [high,P.rho_in g,choose.2,D.disc]
  have eq : h-((q:ℝ)-a) = h+a-q := by ring
  let Q := lift P D.disc
  have low : promote Q q (h+a) X 0 = promote P q h X a := by
    unfold promote
    rw [sub_zero,eq]
    apply Finset.filter_congr
    intro u gu
    have g : u ∈ P.G := (Finset.mem_filter.mp gu).1
    rw [Q.rho_in g,P.rho_in g]
    exact iff_of_eq (congrArg (fun z => h+a-q < z) (lift_R _ _ _))
  have set : active P.G P.rho (h-((q:ℝ)-a)) =
      Q.G.filter (fun u => h+a-q < Q.R u) := by
    rw [eq]
    exact Finset.filter_congr fun u g => by
      rw [P.rho_in g,show Q.R u = P.R u from lift_R _ _ _]
  rw [set] at small
  obtain ⟨_,_,_,_,C,sav⟩ := hard_savings (lift_book E D) one hard
    (fun u g => by rw [shifted (P:=P) D.disc g]; exact reg u g)
    (fun u g => by rw [lift_R]; exact ne u g) small room (by rw [low,← eq]; exact cap)
  apply (pull E D one C).solvable E D stock
  rw [translate_cost P h a X _ D.disc]
  rw [paid_cost] at pay
  have h' := Nat.add_le_add_right (Nat.add_le_add_left sav ((P.Gᶜ \ owners X).card * ⌈h⌉₊)) (l*P.Gᶜ.card)
  rw [show old (lift P D.disc) q (t+a) (h+a) X = old P q (t+a) (h+a) X from rfl,← pay] at h'
  omega

end CrossG

variable {l : ℕ}

theorem Second.early_cross (T : Second P q t h X r a l w b m)
    (M : Mode P q t h X i j r a)
    (one : (q:ℝ)+1 ≤ h+a)
    (reg : ∀ u ∈ P.G, P.shift q (h+a) u ≠ 0)
    (ne : ∀ u ∈ P.G, P.R u ≠ t+a)
    (step : (promote P q h X a).Nonempty)
    (small : w < (active P.G P.rho (h-((q:ℝ)-a))).card)
    (room : b+1+m + P.s 2 ≤ w)
    (cap : b+1+m ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊) :
    Solvable P.v P.s := by
  exact CrossG.early M.toEvent M.support one reg ne step small T.stock
    (by have := T.pay; omega) room cap

end EFX.Board.Selection
