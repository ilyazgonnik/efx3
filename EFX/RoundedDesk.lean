import EFX.RoundedFill

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a p : ℝ} {w l d : ι}

namespace RoundFill

def prio (P : Board ι) (l b : ι) : ℕ :=
  if b ∈ P.G then 2 else if b = l then 1 else 0

def Ask (P : Board ι) (A : Allocation ι) (π S : ι → ℝ) (b c : ι) :=
  ∀ p, p = 0 ∨ 0 < A c p →
    value (P.v b) (A c) + P.v b 0 ≤ (π c + S b)*P.v b 0 + P.v b p

/-- Standard slots obey the append inequality at every row. Adjusted
B slots need it only on G, because F bids are bounded on a lattice. -/
structure Desk (P : Board ι) (q r : ℕ) (h z floor : ℝ) (l : ι)
    (A : Allocation ι) (π S : ι → ℝ) : Prop where
  pos : 0 < r
  nz : 0 ≤ z
  own : ∀ b, value (P.v b) (A b) = (π b + S b)*P.v b 0
  paid : ∀ b, (q : ℝ)*P.rho b ≤ floor + S b
  base : ∀ b c p, 0 < A c p → value (P.v b) (erase (A c) p) ≤ (q : ℝ)*P.v b 1
  grid : ∀ b ∉ P.G, b ≠ l → π b = 0 ∨ π b = h
  chosen : π l = z ∧ A l = parcel r 1
  quoted : ∀ c, (∀ b, Ask P A π S b c) ∨
    ((c = l ∨ c ∈ P.G) ∧ (∀ b ∈ P.G, Ask P A π S b c) ∧
      ∃ u : ℕ, r ≤ u ∧ A c = parcel u 1 ∧ z + ((u : ℝ)-r) ≤ π c)
  upper : ∀ b ∉ P.G, ((r : ℝ)-1)*P.rho b + 1 - S b ≤ (⌈z⌉₊ : ℝ)-((⌈h⌉₊ : ℝ)-h)

variable {A : Allocation ι} {π S : ι → ℝ} {z floor : ℝ} {x : ι → ℕ}
namespace Desk
variable (H : Desk P q r h z floor l A π S)
include H

omit [DecidableEq ι] in
theorem self (b : ι) : value (P.v b) (padded A 0 x b) = (totalPrice π x b + S b)*P.v b 0 := by
  rw [padded_value,H.own,totalPrice]
  ring

theorem enter (D : Level π (prio P l) x floor) (b : ι) :
    (q : ℝ)*P.v b 1 ≤ value (P.v b) (padded A 0 x b) := by
  rw [H.self,← P.rho_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (P.pos b 0).le
  exact (H.paid b).trans (add_le_add (D.1 b) le_rfl)

theorem special (D : Level π (prio P l) x floor) {b c : ι}
    (f : b ∉ P.G) (ne : b ≠ c) (kind : c = l ∨ c ∈ P.G)
    {u : ℕ} (ru : r ≤ u) (cost : z + ((u : ℝ)-r) ≤ π c)
    {k : ℕ} (xk : x c = k+1) :
    ((u : ℝ)-1)*P.rho b + P.R b + k ≤ totalPrice π x b + S b := by
  have lt : prio P l b < prio P l c := by
    rcases kind with rfl|g
    · by_cases G : c ∈ P.G <;> simp [prio,f,G,ne]
    simp [prio,f,g]
    split <;> decide
  have later := (D.2 c (by omega) b).2 lt
  rw [totalPrice,totalPrice,xk,Nat.cast_add,Nat.cast_one] at later
  have ur : (r : ℝ) ≤ u := by exact_mod_cast ru
  have thick := mul_le_of_le_one_right (sub_nonneg.mpr ur)
    ((P.rho_le b).trans (P.outside f).le)
  rw [P.outside f,totalPrice]
  by_cases bl : b = l
  · subst b
    have chosen : (r : ℝ)*P.rho l = z + S l := by
      have o := H.own l
      rw [H.chosen.2,value_parcel,H.chosen.1,← P.rho_mul,← mul_assoc] at o
      exact mul_right_cancel₀ (P.pos l 0).ne' o
    rw [H.chosen.1] at later ⊢
    have z1 : (u : ℝ)+k < (x l : ℝ)+r := by linarith only [later,cost]
    have z2 : u+k+1 ≤ x l + r := Nat.succ_le_of_lt (by exact_mod_cast z1)
    have z3 : (u : ℝ)+k+1 ≤ (x l : ℝ)+r := by exact_mod_cast z2
    linarith only [z3,thick,chosen,P.rho_pos l]
  have le : z + (↑(u-r+k) : ℝ) < π b + (x b : ℝ) := by
    rw [Nat.cast_add,Nat.cast_sub ru]
    linarith only [later,cost]
  have pay := lattice H.nz le (H.grid b f bl) (H.upper b f)
  rw [Nat.cast_add,Nat.cast_sub ru] at pay
  linarith only [thick,pay]

theorem fair (D : Level π (prio P l) x floor) : Fair P.v (padded A 0 x) := by
  apply (fair_iff _ _).mpr
  intro b c g hg
  by_cases ne : b = c
  · subst c
    exact le_add_of_nonneg_right (P.pos _ _).le
  by_cases zero : x c = 0
  · have fixed : padded A 0 x c = A c := by simp [padded,zero]
    rw [fixed] at hg ⊢
    rw [← value_erase (P.v b) _ _ hg]
    exact add_le_add ((H.base b c g hg).trans (H.enter D b)) le_rfl
  obtain ⟨k,xk⟩ := Nat.exists_eq_succ_of_ne_zero zero
  have mem : g = 0 ∨ 0 < A c g := by
    by_cases e : g = 0
    · exact Or.inl e
    right; rwa [padded_fix A 0 x c g e] at hg
  rw [H.self,padded_value,xk,Nat.cast_succ]
  have normal (ask : Ask P A π S b c) :
      value (P.v b) (A c) + ((k:ℝ)+1)*P.v b 0 ≤
      (totalPrice π x b + S b)*P.v b 0 + P.v b g := by
    have le := (D.2 c (by omega) b).1
    rw [totalPrice,xk,Nat.cast_succ] at le
    have limit := mul_le_mul_of_nonneg_right le (P.pos b 0).le
    linarith only [ask g mem,limit]
  rcases H.quoted c with usual|⟨kind,inside,u,ru,shape,cost⟩
  · exact normal (usual b)
  by_cases bg : b ∈ P.G
  · exact normal (inside b bg)
  rw [shape] at mem ⊢
  have bid := H.special D bg ne kind ru cost xk
  have limit := mul_le_mul_of_nonneg_right bid (P.pos b 0).le
  linarith only [P.payB b (H.pos.trans_le ru) g mem,limit]

theorem solve [Nonempty ι] (budget : supply (padded A 0 (due π floor)) 0 ≤ P.s 0)
    (ex : ∀ g, g ≠ 0 → supply (padded A 0 (due π floor)) g = P.s g) :
    Solvable P.v P.s := by
  obtain ⟨x,D,stock⟩ := fill A π (prio P l) floor (P.s 0 - supply (padded A 0 (due π floor)) 0)
  refine ⟨_,?_,H.fair D⟩
  rw [Complete,stock]
  funext g
  by_cases e : g = 0
  · subst g; simp [parcel,Nat.add_sub_of_le budget]
  simp [parcel,Ne.symm e,ex g e]

end Desk
end RoundFill
end EFX.Board
