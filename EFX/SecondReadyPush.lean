import EFX.SecondReadyReturn

noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {D : Layout ι} {T : Finset ι} {Y Z : Allocation ι}

variable {S : Finset ι} {A : Bundle} {W : ℝ}

omit [DecidableEq ι] in
theorem earlier (e : Safe P u W (A + single 1)) : Safe P u W A := by
  have pos : 0 < (A + single 1) 1 := by simp [single]
  have old := (safe_erase pos e).mono (sub_le_self W (P.rho_pos u).le)
  have eq : erase (A + single 1) 1 = A := by
    funext g
    simp [erase]
  rwa [eq] at old

omit [DecidableEq ι] in
theorem earlier_covered (pos : 0 < A 1) (e : Covered P l u v W (A + single 1)) :
    Covered P l u v W A := by
  rcases e with z|⟨g,_,z⟩
  · exact Or.inl (earlier z)
  exact Or.inr ⟨g,pos,earlier z⟩

omit [DecidableEq ι] in
theorem title_paid {L : ℝ} (f : u ∉ P.G) (cap : k+1 ≤ ⌊h⌋₊)
    (lo : base P q t h u ≤ L) (can : P.K u + (k : ℝ)*P.rho u ≤ L) :
    Safe P u L (cb (k+1)) := by
  rw [← cb_step]
  apply cb_append can
  have top : (k : ℝ)+1 ≤ ⌊h⌋₊ := by exact_mod_cast cap
  unfold base at lo
  linarith only [lo,top,P.surplus_nn q t h u,
    mul_le_mul_of_nonneg_left (rhoF f) (show 0 ≤ (k : ℝ)+1 by positivity)]

namespace Final
variable (H : Final P D q t h d k n T Y) (Q : State P D k n Y) (L : Rules P D)
include H Q L

theorem inner (lt : n < D.fuel) (pay : Pay P k Y)
    (g : u ∈ P.G) (vG : v ∈ P.G) :
    Safe P u (BidFirst.bill P u (addB (D.base k) P.G u)) (addB (D.base k) P.G v) := by
  simp only [addB,if_pos g,if_pos vG,← Q.exactG u g,← Q.exactG v vG]
  rcases H.proper k v vG with c|pos
  · rw [Q.exactG v vG,c,plus_b]
    exact (Q.title L lt pay u).mono (le_add_of_nonneg_right (P.rho_pos u).le)
  rw [← Q.exactG _ vG] at pos
  rw [plus_b]
  apply common _ pos
  rcases Q.safe u v with e|⟨_,_,e⟩
  · exact e
  simpa [P.rho_in g] using e

theorem push (lt : n < D.fuel)
    (post : Post P D q t h k Z) (same : ∀ v ∈ P.G, Z v = D.base k v)
    (sub : S ⊆ P.G) (inside : ∀ u ∈ P.G, ∀ v ∈ P.G, Safe P u
      (BidFirst.bill P u (addB (D.base k) S u)) (addB (D.base k) S v)) :
    ∀ u v, Covered P D.layers u v (BidFirst.bill P u (addB Z S u)) (addB Z S v) := by
  have eq (v) (g : v ∈ P.G) : addB Z S v = addB (D.base k) S v := by
    simp only [addB,same v g]
  have off (v) (f : v ∉ P.G) : addB Z S v = Z v :=
    if_neg fun e => f (sub e)
  intro u v
  by_cases g : u ∈ P.G
  · rw [eq u g]
    left
    by_cases vg : v ∈ P.G
    · rw [eq v vg]
      exact inside u g v vg
    rw [off v vg]
    exact (post.outside u g v vg).mono (step_bill _ _ _)
  rw [off u g]
  by_cases vg : v ∈ P.G
  · rw [eq v vg,addB]
    by_cases c : D.base k v = cb k
    · left
      have a := title_paid g (H.next_cap lt L Q) (post.floor u g) (post.pay u g)
      rw [c]
      split
      · rwa [cb_step]
      apply earlier
      rwa [cb_step]
    have s := ((H.guard.guard u g v vg).resolve_left c).mono (post.floor u g)
    rw [L.increment _ _ vg] at s
    split
    · exact s
    exact earlier_covered ((H.proper k v vg).resolve_left c) s
  rw [off v vg]
  exact Or.inl (post.safe u g v vg)

end Final
end EFX.Board.Selection.Last
