import EFX.Check
import EFX.Reduction

namespace EFX
open Check

/-- Each observer strictly distinguishes any two different subbundles of s. -/
def Distinguishes {ι : Type} (v : Values ι) (s : Bundle) : Prop :=
  ∀ i x y, x ≤ s → y ≤ s → value (v i) x = value (v i) y → x = y

namespace Digits

def code (D : ℕ) (x : Bundle) := x 0 + D * (x 1 + D * x 2)

theorem below {a D m n : ℕ} (ha : a < D) (hm : m < n) : a + D*m < D*n := by
  calc
    _ < D * (m+1) := by rw [Nat.mul_succ]; omega
    _ ≤ D*n := Nat.mul_le_mul_left D hm

theorem split {a b m n D : ℕ} (ha : a < D) (hb : b < D)
    (he : a + D*m = b + D*n) : a = b ∧ m = n := by
  rcases lt_trichotomy m n with h|h|h
  · have := below ha h
    omega
  · subst n
    omega
  · have := below hb h
    omega

theorem injective {D : ℕ} {x y : Bundle} (hx : ∀ p, x p < D)
    (hy : ∀ p, y p < D) (he : code D x = code D y) : x = y := by
  obtain ⟨h0,h12⟩ := split (hx 0) (hy 0) he
  obtain ⟨h1,h2⟩ := split (hx 1) (hy 1) h12
  funext p
  fin_cases p
  · exact h0
  · exact h1
  · exact h2

theorem small {D : ℕ} {x : Bundle} (hx : ∀ p, x p < D) :
    code D x < D * (D * D) := below (hx 0) (below (hx 1) (hx 2))

def scale (D : ℕ) : ℤ := ↑(D * (D * D))
def tag (D : ℕ) (p : Good) : ℤ := if p = 0 then 1 else if p = 1 then D else (D : ℤ) * D
def refineRow (D : ℕ) (w : Good → ℤ) : Good → ℤ := fun p => scale D * w p + tag D p

theorem refined (D : ℕ) (w : Good → ℤ) (x : Bundle) :
    utility (refineRow D w) x = scale D * utility w x + code D x := by
  have h0 : tag D 0 = 1 := rfl
  have h1 : tag D 1 = D := rfl
  have h2 : tag D 2 = (D : ℤ) * D := rfl
  simp only [utility,refineRow,h0,h1,h2,code]
  push_cast
  ring

theorem comparison {D : ℕ} (w : Good → ℤ) {x y : Bundle}
    (hy : ∀ p, y p < D)
    (h : utility (refineRow D w) x ≤ utility (refineRow D w) y) :
    utility w x ≤ utility w y := by
  rw [refined,refined] at h
  have hc : (code D y : ℤ) < scale D := by unfold scale; exact_mod_cast small hy
  have hn : 0 ≤ scale D := by unfold scale; positivity
  by_contra hh
  have ht : utility w y + 1 ≤ utility w x := by omega
  have h' := mul_le_mul_of_nonneg_left ht hn
  rw [mul_add,mul_one] at h'
  omega

variable {ι : Type}
def sharpen (D : ℕ) (v : ι → Good → ℤ) := fun i => refineRow D (v i)

theorem sharp_positive {D : ℕ} (hd : 0 < D) {v : ι → Good → ℤ}
    (hv : Positive (integralRows v)) : Positive (integralRows (sharpen D v)) := by
  intro i p
  have hv' : 0 < v i p := by
    have h := hv i p
    unfold integralRows at h
    exact_mod_cast h
  have hs : 0 < scale D := by unfold scale; positivity
  have ht : 0 ≤ tag D p := by unfold tag; split <;> positivity
  have hp : 0 < sharpen D v i p := add_pos_of_pos_of_nonneg (mul_pos hs hv') ht
  unfold integralRows
  exact_mod_cast hp

theorem distinguishes (v : ι → Good → ℤ) (s : Bundle) {D : ℕ}
    (hd : ∀ p, s p < D) :
    Distinguishes (integralRows (sharpen D v)) s := by
  intro i x y hx hy he
  rw [utility_eq,utility_eq] at he
  have h' : utility (refineRow D (v i)) x = utility (refineRow D (v i)) y :=
    Int.cast_injective he
  have h1 (p) := lt_of_le_of_lt (hx p) (hd p)
  have h2 (p) := lt_of_le_of_lt (hy p) (hd p)
  have hu := le_antisymm (comparison (v i) h2 h'.le) (comparison (v i) h1 h'.ge)
  rw [refined,refined,hu] at h'
  apply injective h1 h2
  omega

theorem pullback [Fintype ι] (v : ι → Good → ℤ) (s : Bundle) {D : ℕ}
    (hd : ∀ p, s p < D) (h : Solvable (integralRows (sharpen D v)) s) :
    Solvable (integralRows v) s := by
  obtain ⟨X,hc,hf⟩ := h
  refine ⟨X,hc,?_⟩
  intro i j p hp
  have he := hf i j p hp
  rw [utility_eq,utility_eq] at he ⊢
  have h' : utility (sharpen D v i) (erase (X j) p) ≤ utility (sharpen D v i) (X i) :=
    by exact_mod_cast he
  have h'' := comparison (v i) (x := erase (X j) p)
    (fun q => (complete_le hc i q).trans_lt (hd q)) h'
  exact_mod_cast h''

end Digits
end EFX
