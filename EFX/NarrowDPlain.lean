import EFX.NarrowDSource

/-! The reduction to one unpaid row. A P holder envying the C positions
would exclude all incoming edges from their holders. The only possible
incoming edge would then come from the distinguished position. -/
noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z c y : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v o : ι}
variable {L : P.Ladder q t h X i j r a p d}
variable {Z : Finset ι} {k : ι → ℕ} {π : Equiv.Perm ι}

namespace BlockD
variable (Q : BlockD L n R Z b z k π c)
include Q

theorem cannot_both (f : u ∉ P.G)
    (env : owns P (row0 P q Z b n z) k π u < P.K u + (c:ℝ)*P.rho u)
    (g : v ∉ P.G) (title : π v ∈ Z) :
    BidFirst.bill P v (line (row0 P q Z b n z) k (π u)) ≤
      owns P (row0 P q Z b n z) k π v := by
  refine Q.N.1 u (by simp [active,f]) v (by simp [active,g]) f g ?_
  rw [Bare.c_price title,Q.sameC _ title]
  exact env

theorem only_edge (s : ∀ l ∈ plain P Z b, k l = y)
    (f : u ∉ P.G) (pu : π u ∈ plain P Z b)
    (env : owns P (row0 P q Z b n z) k π u < P.K u + (c:ℝ)*P.rho u) :
    h+(c:ℝ)*P.rho b ≤ (q:ℝ)+1+(y:ℝ)*P.rho b := by
  obtain ⟨v,g,hit⟩ := Q.notP _ pu
  have e : π v = b := by
    rcases Bare.split (P:=P) (Z:=Z) (b:=b) (π v) with title|up|plain|eq
    · exact ((Q.cannot_both f env g title).not_gt hit).elim
    · exact (Q.no_upper g up).elim
    · rw [owns,Bare.p_price plain,Bare.p_price pu,s _ plain,s _ pu] at hit
      exact (lt_irrefl _ hit).elim
    exact eq
  rcases Q.bidder with busy|same
  · exact Q.old_price busy (s _ busy)
  have eq : v = b := π.injective (e.trans same.symm)
  subst v
  rw [owns,same,Q.toBare.b_price,Bare.p_price pu,s _ pu] at hit
  have low : (c:ℝ) ≤ k b := by exact_mod_cast Q.enough
  linarith only [hit,Q.toBare.holder,L.net_nn b,
    mul_le_mul_of_nonneg_right low (P.rho_pos b).le]

theorem no_plain (ys : y ≤ R) (s : ∀ l ∈ plain P Z b, k l = y)
    (f : u ∉ P.G) (pu : π u ∈ plain P Z b) :
    P.K u + (c:ℝ)*P.rho u ≤ owns P (row0 P q Z b n z) k π u := by
  by_contra! env
  have big := Q.only_edge s f pu env
  let T := insert b (plain P Z b)
  have closed : T.image π ⊆ T := by
    intro x mem
    obtain ⟨v,vm,eq⟩ := Finset.mem_image.mp mem
    subst x
    simp only [T,Finset.mem_insert] at vm ⊢
    rcases vm with rfl|hV
    · exact Q.bidder.symm
    have g := (Q.toBare.low_plain hV).1
    rcases Bare.split (P:=P) (Z:=Z) (b:=b) (π v) with title|up|plain|eq
    · have limit := Q.cannot_both f env g title
      rw [Bare.p_price pu,s _ pu,Q.valueC title] at limit
      exact (Q.tie _ hV c y Q.lowC ys (le_antisymm (Q.cheaper big hV) limit)).elim
    · exact (Q.no_upper g up).elim
    · exact Or.inr plain
    exact Or.inl eq
  have full : T.image π = T := Finset.eq_of_subset_of_card_le closed
    (Finset.card_image_of_injective _ π.injective).ge
  have mem : π u ∈ T.image π := by
    rw [full]; exact Finset.mem_insert_of_mem pu
  obtain ⟨v,vm,eq⟩ := Finset.mem_image.mp mem
  have e := π.injective eq
  subst v
  rcases Finset.mem_insert.mp vm with same|pl
  · subst u; exact (not_lt_of_ge Q.old_bid.le) env
  rw [owns,Bare.p_price pu,s _ pu] at env
  exact (Q.cheaper big pl).not_gt env

theorem one_bad (ys : y ≤ R) (s : ∀ l ∈ plain P Z b, k l = y) (f : u ∉ P.G)
    (env : owns P (row0 P q Z b n z) k π u < P.K u + (c:ℝ)*P.rho u) :
    π u = b := by
  rcases Bare.split (P:=P) (Z:=Z) (b:=b) (π u) with title|up|plain|eq
  · exact ((Q.valueC title).ge.not_gt env).elim
  · exact (Q.no_upper f up).elim
  · exact ((Q.no_plain ys s f plain).not_gt env).elim
  exact eq

theorem busy
    (env : owns P (row0 P q Z b n z) k π o < P.K o + (c:ℝ)*P.rho o)
    (eq : π o = b) : π b ∈ plain P Z b := by
  rcases Q.bidder with busy|same
  · exact busy
  have e : o = b := π.injective (eq.trans same.symm)
  subst o
  exact (Q.old_bid.le.not_gt env).elim

end BlockD
end EFX.Board.Narrow
