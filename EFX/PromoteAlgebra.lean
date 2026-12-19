import EFX.PromoteData

/-! The numerical alternatives after the replacement capacity
has been exhausted. No signed subtraction is used in the stock tests. -/
namespace EFX.Board.Selection

namespace After

theorem split {G H K W N T M e D : ℕ} (F : ℕ → ℕ)
    (mono : ∀ {x y}, x ≤ y → F x ≤ F y)
    (lip : ∀ {x y}, x ≤ y → F y + x ≤ F x + y)
    (pop : M + e + K = G) (fit : T ≤ M)
    (paid : T*D < H) (tp : 0 < T)
    (small : W ≤ G → W < N+K+e)
    (fail : T*D + F (W-T) < N+H)
    (over : N+H+K+e+2*T < W+T*D)
    (alt : N ≤ T*D ∨ ∃ y c, N ≤ F y+T*D+c ∧
      y+c+H+K+e+2*T ≤ W ∧ (c=0 ∨ c+H+T≤M)) :
    ∃ v R p : ℕ, 0 < v ∧ v ≤ T ∧ W = R+G+v ∧
      p+v*D+F R = N+H ∧
      (p+v ≤ M ∨ (p ≤ H ∧ v=T) ∨ (R=0 ∧ p+v ≤ M+H)) := by
  have large : G < W := lt_of_not_ge (fun le => by have := small le; omega)
  let v := min T (W-G)
  let R := W-G-v
  have vp : 0 < v := by unfold v; omega
  have vt : v ≤ T := min_le_left _ _
  have vg : v ≤ W-G := min_le_right _ _
  have stock : W = R+G+v := by unfold R; omega
  have left := Nat.mul_le_mul_right D vt
  have upper := mono (show R ≤ W-T by omega)
  let p := N+H-(v*D+F R)
  have pay : p+v*D+F R = N+H := by unfold p; omega
  refine ⟨v,R,p,vp,vt,stock,pay,?_⟩
  by_cases short : W-G ≤ T
  · have eq : v = W-G := min_eq_right short
    exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  have eq : v = T := min_eq_left (by omega)
  rw [eq] at pay stock ⊢
  by_cases ok : p ≤ H
  · exact Or.inr (Or.inl ⟨ok,rfl⟩)
  obtain ⟨y,c,gap,room,cost⟩ := alt.resolve_left (by omega)
  rcases le_total R y with step|step
  · have cmp := lip step
    omega
  have cmp := mono step
  omega

end After
end EFX.Board.Selection
