import EFX.TintFine
import EFX.TintBand

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

open Tint Crossing.Return
variable {Z : Finset ι} {x : ℝ}

/-- Refine any surviving instance before computing its event. The threshold
set is kept fixed, while the event itself is allowed to change. -/
theorem Input.refine_grid [Nonempty ι] (H : P.Input Z x) (none : ¬ Solvable P.v P.s) :
    ∃ Q : Board ι, Q.Input Z x ∧ Q.Tinted ∧ Q.Grid ∧ Q.Fine ∧ ¬ Solvable Q.v Q.s := by
  obtain ⟨U,b,k,pu,eq⟩ := H.rows
  have B := H.rem.toBand
  have S := H.strict
  have mix := H.orders
  rw [eq] at B S mix none
  let w := integralRows (tinted P.G Z P.s U b k)
  have D : Band w P.s 0 1 2 P.G Z P.d x := Tint.band B S
  let Q : Board ι := ⟨w,P.s,P.G,P.d,D.pos,D.group,D.other,P.depth,P.copies,P.small⟩
  have bad : ¬ Solvable w P.s := fun sol => none (Tint.pullback sol)
  have notDense : ¬ ∃ a' b' G' Z' d', Split w P.s a' b' 2 G' Z' d' := by
    rintro ⟨_,_,_,_,_,dense⟩
    exact bad dense.solvable
  have miss : ¬ Sweep.Attained w P.s 2 := fun hit => bad (hit.solvable D.small)
  have both : Mixed w 0 1 := by
    obtain ⟨⟨c,hc⟩,⟨u,hu⟩⟩ := mix
    have pos : (0:ℝ) < scale P.s := by exact_mod_cast Tint.scale_pos P.s
    have eq0 (l : ι) : w l 0 = scale P.s * integralRows (Crossing.Return.rows U b k) l 0 :=
      Int.cast_mul _ _
    have eq1 (l : ι) : w l 1 = scale P.s * integralRows (Crossing.Return.rows U b k) l 1 :=
      Int.cast_mul _ _
    refine ⟨⟨c,?_⟩,⟨u,?_⟩⟩
    · rw [eq0,eq1]; exact mul_lt_mul_of_pos_left hc pos
    · rw [eq0,eq1]; exact mul_lt_mul_of_pos_left hu pos
  obtain ⟨t,g⟩ := Tint.clear (P:=Q) (Z:=Z) (b:=b) (k:=k) pu rfl
  refine ⟨Q,?_,t,g,Tint.fine (P:=Q) (U:=U) (Z:=Z) (b:=b) (k:=k) rfl,bad⟩
  exact ⟨⟨_,fun u => scale P.s*b u,fun u => scale P.s*k u + Tint.tag P.G Z u,mul_pos (Tint.scale_pos P.s) pu,rfl⟩,
    ⟨D,Or.inl H.largeA,notDense,miss⟩,both,Tint.sharp S,H.largeA⟩

end EFX.Board
