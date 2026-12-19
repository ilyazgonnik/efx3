import EFX.NarrowDPlain
import EFX.NarrowReassign

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z c y : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v o : ι}
variable {L : P.Ladder q t h X i j r a p d}
variable {Z : Finset ι} {k : ι → ℕ} {π : Equiv.Perm ι}

/-- In the D-only obstruction no holder of an ordinary pure-A position
envies the C positions. The original bidder is available, and the
reassignment and one additional B can now be made together. -/
theorem Bare.only (D : Bare L n R Z b z)
    (H : Frame P (row0 P q Z b n z) (active P Z) (wallet P q) (R-z))
    (lt : (∑ u,k u) < R-z)
    (S : State P (row0 P q Z b n z) (active P Z) (wallet P q) k π)
    (N : Normal P (row0 P q Z b n z) (active P Z) k π)
    (sameC : ∀ u ∈ Z, k u = c)
    (enough : c ≤ k b)
    (src : ∀ u ∉ P.G, BidFirst.bill P u (line (row0 P q Z b n z) k b) ≤ owns P (row0 P q Z b n z) k π u)
    (bad : ∃ o ∉ P.G, owns P (row0 P q Z b n z) k π o < P.K o + c*P.rho o)
    (paid : ∀ u ∈ P.G, P.K u + c*P.rho u ≤ owns P (row0 P q Z b n z) k π u)
    (small : ∀ u ∈ upper P Z, q+1+k u ≤ q+1-n+(z+k b))
    (group : ∀ u ∈ P.G, u ∈ Z ↔ π u ∈ Z)
    (notP : ∀ l ∈ plain P Z b, ∃ u ∉ P.G, owns P (row0 P q Z b n z) k π u < BidFirst.bill P u (line (row0 P q Z b n z) k l))
    (gt : P.K b < (q:ℝ)+1-n + (z:ℝ)*P.rho b)
    (tie : ∀ l ∈ plain P Z b, ∀ c y : ℕ, c ≤ R → y ≤ R → P.K l + c*P.rho l ≠ q+1+(y:ℝ)*P.rho l) :
    Next P (row0 P q Z b n z) (active P Z) (wallet P q) k := by
  have Q : BlockD L n R Z b z k π c :=
    ⟨D,lt,S,N,sameC,enough,src,bad,paid,small,group,notP,gt,tie⟩
  obtain ⟨y,ys,sameP⟩ := Q.uniform
  obtain ⟨o,f,env⟩ := bad
  have old := Q.one_bad ys sameP f env
  have busy := Q.busy env old
  have floor := Q.old_price busy (sameP _ busy)
  refine D.reassign H lt S sameC sameP enough busy old f env ?_
    (fun _ hu => Q.cheaper floor hu) small group
  intro u ne
  by_contra! blocked
  by_cases g : u ∈ P.G
  · exact (paid u g).not_gt blocked
  exact ne (π.injective ((Q.one_bad ys sameP g blocked).trans old.symm))

end EFX.Board.Narrow
