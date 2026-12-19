import EFX.BidFirstPrices

/-! Literal deletion inequalities in units of A. The additional comparison
against the larger of A and B pays for deleting a restored whole layer. -/
noncomputable section
namespace EFX.Board.BidFirst
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j : ι}

variable {u v : ι} {x y : ℕ} {L : ℝ}

def row (P : Board ι) (u : ι) (p : Good) : ℝ :=
  if p = 0 then 1 else if p = 1 then P.rho u else P.K u

def bill (P : Board ι) (u : ι) (Y : Bundle) :=
  (Y 0 : ℝ) + (Y 1 : ℝ)*P.rho u + (Y 2 : ℝ)*P.K u

def Safe (P : Board ι) (u : ι) (L : ℝ) (Y : Bundle) :=
  bill P u Y ≤ L + P.R u ∧ ∀ p, 0 < Y p → bill P u Y ≤ L + row P u p

def ab (x y : ℕ) := triple 0 1 2 x y 0
def cb (y : ℕ) := triple 0 1 2 0 y 1
theorem labels : Names 0 1 2 := names_of_distinct (by decide) (by decide) (by decide)

section
omit [DecidableEq ι]
theorem row_scale (P : Board ι) (u : ι) (p : Good) :
    row P u p * P.v u 0 = P.v u p := by
  rcases labels.cover p with rfl|rfl|rfl
  · simp [row]
  · simp [row,P.rho_mul]
  · simp [row,P.Kc]

theorem bill_scale (P : Board ι) (u : ι) (Y : Bundle) :
    bill P u Y * P.v u 0 = value (P.v u) Y := by
  rw [bill,add_mul,add_mul,mul_assoc _ (P.rho u),P.rho_mul,mul_assoc _ (P.K u),P.Kc]
  exact (labels.utility _ _).symm

theorem ab_bill (P : Board ι) (u : ι) (x y : ℕ) :
    bill P u (ab x y) = (x : ℝ) + y * P.rho u := by
  simp [bill,ab,labels.fst,labels.snd,labels.thd]

theorem cb_bill (P : Board ι) (u : ι) (y : ℕ) :
    bill P u (cb y) = (y : ℝ)*P.rho u + P.K u := by
  simp [bill,cb,labels.fst,labels.snd,labels.thd]

theorem Safe.mono {Y : Bundle} (s : Safe P u L Y) {L' : ℝ} (le : L ≤ L') : Safe P u L' Y :=
  ⟨s.1.trans (add_le_add_right le _),fun p a => (s.2 p a).trans (add_le_add_right le _)⟩

theorem ab_safe (f : 0 < x → (x : ℝ) + y*P.rho u ≤ L+1)
    (g : (x : ℝ) + y*P.rho u ≤ L + P.rho u) : Safe P u L (ab x y) := by
  unfold Safe
  rw [ab_bill]
  refine ⟨g.trans (add_le_add_left (P.rho_le u) _),?_⟩
  intro p hp
  rcases labels.cover p with rfl|rfl|rfl
  · exact f (by simpa [ab,labels.fst] using hp)
  · simpa [row] using g
  · simp [ab,labels.thd] at hp

theorem a_safe (hi : (x : ℝ) ≤ L+1) : Safe P u L (ab x 0) := by
  unfold Safe
  rw [ab_bill,Nat.cast_zero,zero_mul,add_zero]
  refine ⟨hi.trans (add_le_add_left (P.one_R u) _),?_⟩
  intro p hp
  rcases labels.cover p with rfl|rfl|rfl
  · exact hi
  · simp [ab,labels.snd] at hp
  · simp [ab,labels.thd] at hp

theorem cb_safe (cap : y ≤ 1) (title : P.K u ≤ L) (one : P.R u ≤ L) :
    Safe P u L (cb y) := by
  unfold Safe
  rw [cb_bill]
  have e := mul_le_of_le_one_left (P.rho_pos u).le (show (y : ℝ) ≤ 1 by exact_mod_cast cap)
  have l := e.trans (P.rho_le u)
  refine ⟨by linarith only [l,title],?_⟩
  intro p hp
  rcases labels.cover p with rfl|rfl|rfl
  · simp [cb,labels.fst] at hp
  · simp only [row,show (1 : Good) ≠ 0 by decide,if_false,if_true]
    linarith only [e,title]
  · simp [row]; linarith only [l,one]

end

theorem Support.one (C : Support P q t h X a) (E : P.Event q t h X i j r) (u : ι) :
    P.R u ≤ h + net P q t h X a u :=
  (le_mul_of_one_le_left (zero_le_one.trans (P.one_R u)) E.book.one).trans (C.floor E u)

theorem ordinary_safe (E : P.Event q t h X i j r) (C : Support P q t h X a)
    (u : ι) (g : v ∈ P.G) (n : X v ≠ none) :
    Safe P u (h + net P q t h X a u) (ab (height P q t h X a v) (bcount P q X v)) := by
  apply ab_safe
  · intro pos
    have k := height_min g n pos
    by_cases f : u ∈ P.G
    · linarith only [k,C.priceG f g n]
    linarith only [k,C.priceF E f g n,rhoF f]
  by_cases pos : 0 < height P q t h X a v
  · have k := height_min g n pos
    by_cases f : u ∈ P.G
    · linarith only [k,C.priceG f g n,rhoG f]
    linarith only [k,C.priceF E f g n]
  rw [Nat.eq_zero_of_not_pos pos,Nat.cast_zero,zero_add]
  have b : (bcount P q X v : ℝ) ≤ (q : ℝ)+1 := by exact_mod_cast (b_bounds g n q).2
  linarith only [C.floor E u,mul_le_mul_of_nonneg_right b (P.rho_pos u).le,
    mul_le_mul_of_nonneg_left (P.rho_le u) (Nat.cast_nonneg q (α := ℝ))]

end EFX.Board.BidFirst
