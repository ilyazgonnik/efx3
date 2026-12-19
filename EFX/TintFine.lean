import EFX.TintGrid

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

def Fine (P : Board ι) : Prop :=
  ∃ A : ℤ, (∀ b, ∃ d : ℤ, P.rho b * A = d) ∧ (∀ b (z : ℤ), P.K b * A ≠ z)

namespace Tint
open Crossing.Return
variable {Z : Finset ι} {U : ℤ} {b k : ι → ℤ}
theorem fine (eq : P.v = integralRows (tinted P.G Z P.s U b k)) : P.Fine := by
  let N := scale P.s
  have n : (N : ℝ) ≠ 0 := by exact_mod_cast (show 0 < N from scale_pos _).ne'
  refine ⟨U,?_,?_⟩
  · intro l
    refine ⟨b l,?_⟩
    apply mul_left_cancel₀ n
    have a := (equations eq l).1
    push_cast at a
    change P.rho l * (↑N * ↑U) = ↑N * ↑(b l) at a
    rw [← a]; ring
  · intro l z bad
    have ek := (equations eq l).2
    change P.K l * (↑(N * U) : ℝ) = ↑(N * k l + tag P.G Z l) at ek
    have htag : tag P.G Z l ≠ 0 := by unfold tag; split_ifs <;> decide
    have bound := size_tag P.G Z l
    apply incongruent P.s _ htag (by omega) (by omega) (k l) z
    apply (show Function.Injective (fun z : ℤ => (z : ℝ)) from Int.cast_injective)
    change (↑(N*k l+tag P.G Z l) : ℝ) = ↑(N*z)
    rw [← ek,Int.cast_mul N U,Int.cast_mul N z,← bad]
    ring
end Tint

variable {p : ℝ} {d : ι}

theorem Ladder.fine_height (L : P.Ladder q t h X i j r a p d)
    (M : P.Peak q t h r (a+p)) (fine : P.Fine) (k : ℕ) : h+a ≠ k := by
  obtain ⟨A,rows,odd⟩ := fine
  intro eq
  rcases eq_or_ne a 0 with z|nz
  · apply odd j ((k:ℤ)*A)
    rw [L.tie,Int.cast_mul,Int.cast_natCast,← eq,z,add_zero]
  have pos := lt_of_le_of_ne L.disc nz.symm
  obtain ⟨v,ev⟩ := M.attained
  have g : v ∈ P.G := by
    by_contra f
    linarith only [ev,pos,L.top v f]
  have low : X v = some false := by
    by_contra ne
    have e := L.insideTop v g
    rw [if_neg ne] at e
    linarith only [ev,pos,e]
  have ch := L.choice v
  rw [low] at ch
  rw [bid_in g,lower_eq ch,← P.rho_in g] at ev
  obtain ⟨u,hu⟩ := rows v
  obtain ⟨s,hs⟩ := rows d
  have pr := L.price
  rw [mixedBid,P.outside L.donor] at pr
  obtain ⟨l,sl⟩ : ∃ l, P.K l = h + P.surplus q t h d := by
    have c := L.choice d
    rcases e : X d with _|(_|_) <;> rw [e] at c
    · exact ⟨d,by rw [title_eq c]; ring⟩
    · exact ⟨j,by rw [L.tie,lower_eq c,P.outside L.donor]; ring⟩
    · exact (L.donor c.2.2).elim
  have formula : P.K l = (k:ℝ) - (r*P.rho v - q*(P.rho v-1)) +
      (((r:ℝ)-1)*P.rho d+1) := by linarith only [ev,eq,pr,sl]
  apply odd l ((k:ℤ)*A - (r*u-q*(u-A)) + (((r:ℤ)-1)*s+A))
  push_cast
  rw [formula,← hu,← hs]
  ring

end EFX.Board
