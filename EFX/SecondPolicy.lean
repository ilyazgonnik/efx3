import EFX.SecondData
import EFX.SecondQueue

/-! Physical caps after any number of active source appends. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

open Selection
variable (L : Frame P q t h X i j r a l w b m)
variable {F : Finset ι} {T x y : ℕ}

def guardFloor (_L : Frame P q t h X i j r a l w b m) (F : Finset ι) (u : ι) :=
  (if u ∈ P.G then h else if u ∈ F then (⌊h⌋₊ : ℝ) else (⌊h⌋₊ : ℝ)+1) + net P q t h X a u

def shape (_L : Frame P q t h X i j r a l w b m) (z m : ℕ) (w : Bundle) :=
  (∃ k, k ≤ z+m ∧ w = ab (⌊h⌋₊-b) k) ∨
  (∃ k, k ≤ 1+m ∧ w = ab ⌊h⌋₊ k)

include L

theorem higher (F : Finset ι) (u : ι) : L.low u ≤ guardFloor L F u := by
  unfold Frame.low guardFloor
  split
  · exact le_rfl
  split
  · exact le_rfl
  linarith

theorem inactive (out : u ∉ F)
    (f : u ∉ P.G → (x : ℝ) + ((y : ℝ)-1)*P.rho u ≤ (⌊h⌋₊ : ℝ)+1 + net P q t h X a u)
    (g : u ∈ P.G → (x : ℝ) + y*P.rho u ≤ h + net P q t h X a u + 1) :
    Safe P u (guardFloor L F u) (ab x y) := by
  by_cases m : u ∈ P.G
  · rw [guardFloor,if_pos m]
    exact ab_safe (fun _ => g m) (by linarith only [g m,rhoG m])
  rw [guardFloor,if_neg m,if_neg out]
  exact ab_safe (fun _ => by linarith only [f m,rhoF m]) (by linarith only [f m])

theorem donor_cap
    (out : u ∉ F) (cap : y < w) :
    Safe P u (guardFloor L F u) (ab (⌊h⌋₊ - b) y) := by
  have room := L.room
  have er : (y : ℝ)+1 ≤ w := by exact_mod_cast cap
  have cmp := mul_le_mul_of_nonneg_right er (P.rho_pos u).le
  apply inactive L out
  · intro f
    rw [Nat.cast_sub room]
    linarith only [cmp,L.F f,P.rho_pos u]
  intro g
  rw [Nat.cast_sub room]
  have le := Nat.floor_le (zero_le_one.trans (P.unit.trans L.toEvent.floor))
  linarith only [cmp,L.G g,rhoG g,le]

theorem normal_cap (sel : Selected P q t h X a b d z) (depth : b < z)
    (out : u ∉ F) (cap : y + z ≤ w) :
    Safe P u (guardFloor L F u) (ab ⌊h⌋₊ y) := by
  have er : (y : ℝ)+z ≤ w := by exact_mod_cast cap
  have cmp := mul_le_mul_of_nonneg_right er (P.rho_pos u).le
  apply inactive L out
  · intro f
    have m : (b : ℝ) + net P q t h X a d ≤ (z : ℝ)*P.rho d := sel.meets
    rcases le_total (P.rho d) (P.rho u) with l|l
    · have sub := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg z (α := ℝ))
      linarith only [m,sub,cmp,L.F f,L.net_nn d]
    by_cases py : 0 < y
    · have e : (1 : ℝ) ≤ y := by exact_mod_cast py
      have gain := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr e)
      have price := mul_le_mul_of_nonneg_right er (P.rho_pos d).le
      linarith only [m,gain,price,L.F sel.donor,L.net_nn u]
    rw [Nat.eq_zero_of_not_pos py,Nat.cast_zero]
    linarith only [L.net_nn u,P.rho_pos u]
  intro g
  have le := Nat.floor_le (zero_le_one.trans (P.unit.trans L.toEvent.floor))
  have step : (b : ℝ)+1 ≤ z := by exact_mod_cast depth
  have zb := le_mul_of_one_le_right (Nat.cast_nonneg z (α := ℝ)) (rhoG g)
  linarith only [cmp,step,zb,L.G g,le]

theorem policy
    (sel : Selected P q t h X a b d z)
    (depth : b < z) (ne : F.Nonempty) (side : ∀ u ∈ F, u ∉ P.G)
    (cap : T + z + 1 ≤ w) : Policy P F (shape L z) (guardFloor L F) T := by
  refine ⟨ne,side,fun u => (L.lower_floor_one u).trans (higher L _ _),?_,?_,?_,?_,?_⟩
  · intro u f
    have k : P.K u ≤ h + net P q t h X a u := L.first_support.title u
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
      exact donor_cap L out (by omega)
    rw [ab_step]
    exact normal_cap L sel depth out (by omega)

end EFX.Board.BidFirst.Shifted
