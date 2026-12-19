import EFX.Tint

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

/-- Half the integral scale. F rows are fully integral, C in every G row
is off the grid. -/
def Grid (P : Board ι) : Prop :=
  ∃ A : ℤ, (∀ b, ∃ d : ℤ, P.rho b * A = d) ∧
    (∀ b ∈ P.G, ∀ z : ℤ, P.K b * A ≠ z) ∧
    ∀ b ∉ P.G, ∃ z : ℤ, P.K b * A = z

namespace Tint
open Crossing.Return Check
variable {Z : Finset ι} {U : ℤ} {b k : ι → ℤ}

theorem equations (eq : P.v = integralRows (tinted P.G Z P.s U b k)) (u : ι) :
    P.rho u * (scale P.s * U : ℤ) = ↑(scale P.s * b u) ∧
    P.K u * (scale P.s * U : ℤ) = ↑(scale P.s * k u + tag P.G Z u) := by
  have ea : P.v u 0 = ↑(scale P.s * U) := by rw [eq]; rfl
  rw [← ea,P.rho_mul,P.Kc,eq]
  exact ⟨rfl,rfl⟩

theorem clear (pos : 0 < U) (eq : P.v = integralRows (tinted P.G Z P.s U b k)) :
    P.Tinted ∧ P.Grid := by
  let N := scale P.s
  have hN : 0 < N := scale_pos _
  have n : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hu (l : ι) : P.rho l * (↑U : ℝ) = b l := by
    apply mul_left_cancel₀ n
    have a := (equations eq l).1
    push_cast at a
    change P.rho l * (↑N * ↑U) = ↑N * ↑(b l) at a
    rw [← a]; ring
  have ek (l : ι) := (equations eq l).2
  change ∀ l, P.K l * (↑(N * U) : ℝ) = ↑(N * k l + tag P.G Z l) at ek
  constructor
  · refine ⟨U,pos,?_,?_,?_⟩
    · intro l
      by_cases g : l ∈ P.G
      · exact ⟨b l,by rw [← P.rho_in g,hu]⟩
      · exact ⟨U,by rw [P.outside g,one_mul]⟩
    · intro l z bad
      have htag : tag P.G Z l ≠ 0 := by unfold tag; split_ifs <;> decide
      have bound := size_tag P.G Z l
      apply incongruent P.s _ htag (by omega) (by omega) (k l) z
      apply (show Function.Injective (fun z : ℤ => (z : ℝ)) from Int.cast_injective)
      change (↑(N*k l+tag P.G Z l) : ℝ) = ↑(N*z)
      rw [← ek,Int.cast_mul N U,Int.cast_mul N z,← bad]
      ring
    · intro l g c f z bad
      have htag : tag P.G Z l - tag P.G Z c ≠ 0 := by
        simp only [tag,if_pos g,if_neg f]
        split_ifs <;> decide
      have u := size_tag P.G Z l
      have v := size_tag P.G Z c
      apply incongruent P.s _ htag (by omega) (by omega) (k l-k c) z
      apply (show Function.Injective (fun z : ℤ => (z : ℝ)) from Int.cast_injective)
      have e : N*(k l-k c)+(tag P.G Z l - tag P.G Z c) =
          (N*k l+tag P.G Z l)-(N*k c+tag P.G Z c) := by ring
      change (↑(N*(k l-k c)+(tag P.G Z l - tag P.G Z c)) : ℝ) = ↑(N*z)
      rw [e,Int.cast_sub,← ek,← ek,Int.cast_mul N U,Int.cast_mul N z,← bad]
      ring
  · let M : ℤ := 4*((P.s 2 : ℤ)+1)
    have em : N = 2*M := by unfold N scale M; ring
    refine ⟨M*U,?_,?_,?_⟩
    · intro l
      refine ⟨M*b l,?_⟩
      rw [Int.cast_mul M U,Int.cast_mul M (b l),← hu l]; ring
    · intro l g z bad
      have e := ek l
      rw [em] at e
      have e' : P.K l * (↑(2*M*U) : ℝ) = 2 * z := by
        rw [← bad,Int.cast_mul M U,Int.cast_mul (2*M) U,Int.cast_mul 2 M]
        norm_num; ring
      rw [e'] at e
      norm_cast at e
      simp only [tag,if_pos g,mul_assoc 2 M (k l)] at e
      split_ifs at e <;> omega
    · intro l f
      refine ⟨M*k l + (if l ∈ Z then 1 else -1),?_⟩
      have e := ek l
      simp only [em,tag,if_neg f] at e
      split_ifs at e ⊢ <;> push_cast at e ⊢ <;> linarith

end Tint
end EFX.Board
