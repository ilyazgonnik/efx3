import EFX.LadderLayer

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


variable {u v : ι} {A Z : ι → ℕ}

def atD (r : ℕ) (d : ι) (v : ι) := if v = d then r else 0
def quote (p : ℝ) (d : ι) (v : ι) : ℝ := if v = d then p else 0
def Bill (_ : P.Ladder q t h X i j r a p d) (A : ι → ℕ) (u : ι) := A u + quote p d u

structure Concentrated (L : P.Ladder q t h X i j r a p d) (A Z : ι → ℕ) : Prop where
  sumA : (∑ u ∈ L.pool d, A u) + (∑ u ∈ L.gset, Z u) = P.s 0
  gcap : ∀ v ∈ L.gset, 0 < Z v → L.charge v + Z v - 1 < h
  gg : ∀ v ∈ L.gset, 0 < Z v → ∀ u ∈ L.gset,
    L.charge v + Z v - 1 ≤ L.charge u + Z u
  fcap : ∀ v ∈ L.pool d, L.Bill A v - 1 ≤ h
  gf : ∀ v ∈ L.pool d, ∀ u ∈ L.gset, L.Bill A v - 1 ≤ L.charge u + Z u
  ff : ∀ v ∈ L.pool d, ∀ u ∈ L.others d, L.Bill A v - 1 ≤ A u
  df : ∀ v ∈ L.others d, (A v : ℝ)-1 ≤ A d + r*P.rho d
  fg : ∀ v ∈ L.gset, 0 < Z v → ∀ u ∈ L.others d, loss P u (Z v) (L.countB v) ≤ A u
  dg : ∀ v ∈ L.gset, 0 < Z v → loss P d (Z v) (L.countB v) ≤ A d + r*P.rho d
  fbare : ∀ u ∈ L.others d, (q : ℝ)*P.rho u ≤ A u
  dbare : (q : ℝ) - r ≤ A d

include L

theorem donor_loss (u : ι) (x : ℕ) : loss P u x r ≤ x + p - 1 + L.net u := by
  by_cases g : u ∈ P.G
  · rw [lossG g]; linarith only [L.G g]
  rw [lossF g x L.pos]; linarith only [L.F g]

theorem f_loss (u v : ι) (A : ι → ℕ) :
    loss P u (A v) (atD r d v) ≤ L.Bill A v - 1 + L.net u := by
  by_cases e : v = d
  · subst v
    simpa [Bill,quote,atD] using L.donor_loss u (A d)
  simp [atD,e,loss,Bill,quote,L.net_nn u]

theorem single (C : L.Concentrated A Z) : Solvable P.v P.s := by
  apply Layer.solve (L := L) (b := d) (A := A) (B := atD r d) (Z := Z)
  refine ⟨L.donor,C.sumA,?_,C.gcap,C.gg,?_,?_,?_,?_,?_⟩
  · simp [atD,pool]
  · intro u g
    rcases Finset.mem_insert.mp g with e|e
    · subst u
      simp only [score,atD,if_true]
      have l := mul_le_mul_of_nonneg_left (L.outer L.donor) (sub_nonneg.mpr L.atLeast)
      linarith only [l,C.dbare]
    simpa [score,atD,L.other_ne e] using C.fbare u e
  · intro u g v m pos
    rcases Finset.mem_insert.mp g with e|e
    · subst u; simpa [score,atD] using C.dg v m pos
    simpa [score,atD,L.other_ne e] using C.fg v m pos u e
  · intro u g v m
    rcases Finset.mem_insert.mp g with e|e
    · subst u
      rcases Finset.mem_insert.mp m with m|m
      · subst v
        simp only [atD,if_true,score]
        rw [lossF L.donor _ L.pos]
        linarith only [P.rho_pos d]
      simpa [atD,score,loss,L.other_ne m] using C.df v m
    have f := L.f_loss u v A
    rw [L.fzero (L.other_f e),add_zero] at f
    simpa [score,atD,L.other_ne e] using f.trans (C.ff v m u e)
  · intro u g v m
    exact (L.f_loss u v A).trans (add_le_add (C.gf v m u g) le_rfl)
  · intro u _ v m
    exact (L.f_loss u v A).trans (add_le_add (C.fcap v m) le_rfl)

end Ladder
end EFX.Board
