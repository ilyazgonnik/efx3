import EFX.TintGrid

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

namespace Ladder
variable {d : ι} {p : ℝ}
theorem shift_regular (L : P.Ladder q t h X i j r a p d)
    (peak : P.Peak q t h r (a+p)) (grid : P.Grid) :
    (∀ b ∈ P.G, P.shift q (h+a) b ≠ 0) ∧ (∀ b ∈ P.G, P.R b ≠ t+a) := by
  obtain ⟨A,bvals,odd,even⟩ := grid
  obtain ⟨v,hv⟩ := even j L.outside
  rw [L.tie] at hv
  obtain ⟨z,hz⟩ := bvals d
  have pr : ∃ w : ℤ, p * A = w := by
    obtain ⟨c,hc⟩ := even d L.donor
    have ch := L.choice d
    have sur : ∃ e : ℤ, P.surplus q t h d * A = e := by
      rcases e : X d with _|(_|_) <;> rw [e] at ch
      · refine ⟨c-v,?_⟩
        rw [title_eq ch,sub_mul,hc,hv,Int.cast_sub]
      · refine ⟨0,?_⟩
        rw [lower_eq ch,P.outside L.donor]; simp
      · exact (L.donor ch.2.2).elim
    obtain ⟨f,hf⟩ := sur
    refine ⟨((r:ℤ)-1)*z+A-f,?_⟩
    rw [← L.price,mixedBid,P.outside L.donor,sub_mul,add_mul,mul_assoc,hz,hf]
    push_cast
    ring
  have disc : ∃ w : ℤ, a * A = w := by
    by_cases zero : a = 0
    · exact ⟨0,by simp [zero]⟩
    have ap := lt_of_le_of_ne L.disc (Ne.symm zero)
    obtain ⟨c,eq⟩ := peak.attained
    have g : c ∈ P.G := by
      by_contra bad
      have cmp := L.top c bad
      linarith
    have cl : X c = some false := by
      by_contra bad
      have cmp := L.insideTop c g
      rw [if_neg bad] at cmp
      linarith
    have ch := L.choice c
    rw [cl] at ch
    rw [bid_in g,lower_eq ch,← P.rho_in g] at eq
    obtain ⟨u,hu⟩ := bvals c
    obtain ⟨w,hw⟩ := pr
    refine ⟨(r:ℤ)*u-q*(u-A)-w,?_⟩
    push_cast
    rw [← hu,← hw]
    have ha : a = r*P.rho c - q*(P.rho c-1) - p := by linarith
    rw [ha]; ring
  obtain ⟨w,hw⟩ := disc
  constructor
  · intro c g eq
    unfold shift at eq
    obtain ⟨u,hu⟩ := bvals c
    rw [P.rho_in g] at hu
    apply odd c g ((q:ℤ)*u + (v+w-q*A))
    push_cast
    rw [← hu,← hv,← hw]
    have e : P.K c = q*P.R c + (h+a-q) := by linarith
    rw [e]; ring
  · intro c g eq
    obtain ⟨u,hu⟩ := bvals c
    obtain ⟨z',hz'⟩ := bvals i
    rw [P.rho_in g] at hu
    rw [P.rho_in L.inside] at hz'
    apply odd i L.inside (((q:ℤ)+1)*z'+v-q*A-u+w)
    push_cast
    rw [← hz',← hv,← hu,← hw,eq,L.marginal]
    ring

end Ladder
end EFX.Board
