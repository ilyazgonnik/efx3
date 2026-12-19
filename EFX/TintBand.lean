import EFX.Tint

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

namespace Tint
open Crossing.Return
variable {Z G : Finset ι} {U : ℤ} {b k : ι → ℤ} {s : Bundle} {p : ℝ} {d : ℕ}

omit [Fintype ι] in
theorem positive (H : Positive (integralRows (rows U b k))) :
    Positive (integralRows (tinted G Z s U b k)) := by
  intro i f
  have a : 0 < rows U b k i f := by
    have u := H i f
    unfold integralRows at u; exact_mod_cast u
  apply Int.cast_pos.mpr
  have g := big_scale s
  have bound := size_tag G Z i
  have u := mul_le_mul_of_nonneg_left (show 1 ≤ rows U b k i f by omega) (scale_pos s).le
  rw [mul_one] at u
  fin_cases f <;> simp [tinted,rows] at u ⊢ <;> omega

omit [Fintype ι] in
theorem sharp (H : Distinguishes (integralRows (rows U b k)) s) :
    Distinguishes (integralRows (tinted G Z s U b k)) s := by
  intro i x y hx hy e
  apply H i x y hx hy
  exact le_antisymm (comparison i hx hy e.le) (comparison i hy hx e.ge)

theorem band (H : Band (integralRows (rows U b k)) s 0 1 2 G Z d p)
    (S : Distinguishes (integralRows (rows U b k)) s) :
    Band (integralRows (tinted G Z s U b k)) s 0 1 2 G Z d p := by
  let v := integralRows (rows U b k)
  let w := integralRows (tinted G Z s U b k)
  have pos : (0:ℝ) < scale s := by exact_mod_cast scale_pos s
  have ga (u : ι) : w u 0 = scale s * v u 0 := Int.cast_mul _ _
  have gb (u : ι) : w u 1 = scale s * v u 1 := Int.cast_mul _ _
  have gc (u : ι) : w u 2 = scale s * v u 2 + tag G Z u := by
    simp [w,v,tinted,integralRows,rows]
  have group (u : ι) (g : u ∈ G) : w u 0 ≤ w u 1 := by
    rw [ga,gb]; exact mul_le_mul_of_nonneg_left (H.group u g) pos.le
  have other (u : ι) (f : u ∉ G) : w u 1 ≤ w u 0 := by
    rw [ga,gb]; exact mul_le_mul_of_nonneg_left (H.other u f) pos.le
  have prod (u : ι) : p * big w 0 1 u = scale s * (p * big v 0 1 u) := by
    unfold big
    by_cases g : u ∈ G
    · rw [max_eq_right (group u g),max_eq_right (H.group u g),gb]
      change p * (↑(scale s) * v u 1) = ↑(scale s) * (p * v u 1)
      ring
    · rw [max_eq_left (other u g),max_eq_left (H.other u g),ga]
      change p * (↑(scale s) * v u 0) = ↑(scale s) * (p * v u 0)
      ring
  refine ⟨H.n,positive H.pos,H.nonempty,?_,H.small,group,other,H.count,H.depth,
    H.lower,H.upper,?_,?_⟩
  · obtain ⟨t,chosen,scarce⟩ := H.scarce
    have fit (f : Good) : single f ≤ s := by
      intro u
      by_cases e : f = u
      · rw [single,if_pos e]
        exact H.nonempty _
      simp [single,e]
    refine ⟨t,?_,scarce⟩
    intro u f
    by_contra! reverse
    have back := comparison u (fit (t u)) (fit f) (G := G) (Z := Z) (U := U)
      (b := b) (k := k) (by simpa using reverse.le)
    have equal := S u _ _ (fit (t u)) (fit f) (le_antisymm back (by simpa using chosen u f))
    have eq : value (w u) (single (t u)) = value (w u) (single f) := by rw [equal]
    simp only [value_single] at eq
    exact reverse.ne eq
  · intro u z
    change p * big w 0 1 u ≤ w u 2
    rw [prod,gc]
    apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (H.winner u z) pos.le)
    simp only [tag,if_pos z]; split <;> norm_num
  · intro u z
    change w u 2 ≤ p * big w 0 1 u
    rw [prod,gc]
    refine (add_le_of_nonpos_right ?_).trans (mul_le_mul_of_nonneg_left (H.loser u z) pos.le)
    simp only [tag,if_neg z]; split <;> norm_num

end Tint
end EFX.Board
