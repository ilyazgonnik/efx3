import EFX.BidFirstLate
import EFX.BidFirstQueue

/-! Caps for all mixed targets throughout the active distribution.
A bound follows a bundle through every permutation. -/
noncomputable section
namespace EFX.Board.BidFirst
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable (L : P.Ladder q t h X i j r a p d)

variable {F : Finset ι} {T x y : ℕ}

def guardFloor (L : P.Ladder q t h X i j r a p d) (F : Finset ι) (u : ι) :=
  (if u ∈ P.G then h else if u ∈ F then (⌊h⌋₊ : ℝ) else (⌊h⌋₊ : ℝ)+1) + L.net u

def shape (L : P.Ladder q t h X i j r a p d) (z m : ℕ) (w : Bundle) :=
  (∃ k, k ≤ z+m ∧ w = ab (⌊h⌋₊-L.height) k) ∨
  (∃ k, k ≤ 1+m ∧ w = ab ⌊h⌋₊ k)

include L

theorem higher (F : Finset ι) (u : ι) : lowerFloor L u ≤ guardFloor L F u := by
  unfold lowerFloor guardFloor
  split
  · exact le_rfl
  split
  · exact le_rfl
  linarith

theorem inactive (out : u ∉ F)
    (f : u ∉ P.G → (x : ℝ) + ((y : ℝ)-1)*P.rho u ≤ (⌊h⌋₊ : ℝ)+1 + L.net u)
    (g : u ∈ P.G → (x : ℝ) + y*P.rho u ≤ h + L.net u + 1) :
    Safe P u (guardFloor L F u) (ab x y) := by
  by_cases m : u ∈ P.G
  · rw [guardFloor,if_pos m]
    exact ab_safe (fun _ => g m) (by linarith only [g m,rhoG m])
  rw [guardFloor,if_neg m,if_neg out]
  exact ab_safe (fun _ => by linarith only [f m,rhoF m]) (by linarith only [f m])

theorem donor_cap (late : h - (⌊h⌋₊ : ℝ) < L.omega)
    (out : u ∉ F) (cap : y < r) :
    Safe P u (guardFloor L F u) (ab (⌊h⌋₊ - L.height) y) := by
  have room : L.height ≤ ⌊h⌋₊ := by
    have := short_depth L late
    have := L.bound
    have := floor_ge L
    omega
  have er : (y : ℝ)+1 ≤ r := by exact_mod_cast cap
  have cmp := mul_le_mul_of_nonneg_right er (P.rho_pos u).le
  apply inactive L out
  · intro f
    rw [Nat.cast_sub room]
    linarith only [cmp,L.F f,P.rho_pos u,L.p_eq,omega_lt L]
  intro g
  rw [Nat.cast_sub room]
  have le := Nat.floor_le (zero_le_one.trans (P.unit.trans L.floor))
  linarith only [cmp,L.G g,rhoG g,L.p_eq,omega_lt L,le]

theorem normal_cap (sel : Selected P q t h X a L.height b z) (depth : L.height < z)
    (out : u ∉ F) (cap : y + z ≤ r) :
    Safe P u (guardFloor L F u) (ab ⌊h⌋₊ y) := by
  have er : (y : ℝ)+z ≤ r := by exact_mod_cast cap
  have cmp := mul_le_mul_of_nonneg_right er (P.rho_pos u).le
  apply inactive L out
  · intro f
    have m : (L.height : ℝ) + L.net b ≤ (z : ℝ)*P.rho b := sel.meets
    rcases le_total (P.rho b) (P.rho u) with l|l
    · have sub := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg z (α := ℝ))
      linarith only [m,sub,cmp,L.F f,L.net_nn b,L.p_eq,omega_lt L]
    by_cases py : 0 < y
    · have e : (1 : ℝ) ≤ y := by exact_mod_cast py
      have gain := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr e)
      have price := mul_le_mul_of_nonneg_right er (P.rho_pos b).le
      linarith only [m,gain,price,L.F sel.donor,L.net_nn u,L.p_eq,omega_lt L]
    rw [Nat.eq_zero_of_not_pos py,Nat.cast_zero]
    linarith only [L.net_nn u,P.rho_pos u]
  intro g
  have le := Nat.floor_le (zero_le_one.trans (P.unit.trans L.floor))
  have step : (L.height : ℝ)+1 ≤ z := by exact_mod_cast depth
  have zb := le_mul_of_one_le_right (Nat.cast_nonneg z (α := ℝ)) (rhoG g)
  linarith only [cmp,step,zb,L.G g,L.p_eq,omega_lt L,le]

theorem policy (late : h - (⌊h⌋₊ : ℝ) < L.omega)
    (sel : Selected P q t h X a L.height b z)
    (depth : L.height < z) (ne : F.Nonempty) (side : ∀ u ∈ F, u ∉ P.G)
    (cap : T + z + 1 ≤ r) : Policy P F (shape L z) (guardFloor L F) T := by
  refine ⟨ne,side,fun u => (lower_floor_one L u).trans (higher L _ _),?_,?_,?_,?_,?_⟩
  · intro u f
    have k : P.K u ≤ h + L.net u := L.first_support.title u
    unfold guardFloor
    by_cases g : u ∈ P.G
    · rwa [if_pos g]
    rw [if_neg g,if_neg f]
    linarith only [k,Nat.lt_floor_add_one h]
  · intro m _ w e
    rcases e with ⟨k,l,rfl⟩|⟨k,l,rfl⟩
    · exact Or.inl ⟨k,by omega,rfl⟩
    exact Or.inr ⟨k,by omega,rfl⟩
  · intro m _ w e
    rcases e with ⟨k,l,rfl⟩|⟨k,l,rfl⟩
    · exact Or.inl ⟨k+1,by omega,ab_step _ _⟩
    exact Or.inr ⟨k+1,by omega,ab_step _ _⟩
  · intro m _ w e
    rcases e with ⟨k,l,rfl⟩|⟨k,l,rfl⟩ <;> exact labels.thd _ _ _
  · intro m lt w e u out
    rcases e with ⟨k,l,rfl⟩|⟨k,l,rfl⟩
    · rw [ab_step]
      exact donor_cap L late out (by omega)
    rw [ab_step]
    exact normal_cap L sel depth out (by omega)

end EFX.Board.BidFirst
