import EFX.PriceContact
import EFX.FinishDeep

noncomputable section
namespace EFX.Board
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

/-- The first missing integer at any jump. There is no restriction on the
stock of A or on the size of either group. -/
theorem Event.first (E : P.Event q t h X i j 1) : Solvable P.v P.s := by
  letI : Nonempty ι := ⟨i⟩
  have H := E.book
  by_cases a : P.s 0 < q*(P.Gᶜ \ owners X).card
  · exact H.first_low rfl a
  let m := P.s 0 - q*(P.Gᶜ \ owners X).card
  have eq : q*(P.Gᶜ \ owners X).card + m = P.s 0 := Nat.add_sub_of_le (le_of_not_gt a)
  rcases H.stop m with ⟨n,x,le,D,sat⟩|⟨x,D⟩
  · obtain ⟨l,A⟩ := E.auction (Nat.zero_lt_one) E.bound
    obtain ⟨π,M⟩ := A.route
    exact M.close H D A sat (by omega)
  · exact H.phantom D rfl eq

theorem Input.short [Nonempty ι] {Z : Finset ι} {p : ℝ}
    (H : P.Input Z p) (short : P.d = 1) : Solvable P.v P.s := by
  rcases H.outcomes with sol|⟨q,t,h,W,i,j,r,E⟩|deep|cut
  · exact sol
  · have : r = 1 := by have := E.bound; have := E.layer; have := E.pos; omega
    subst r
    exact E.first
  · exact deep_solved P Z p H deep
  · exact cut_solved P Z p H cut

end EFX.Board
