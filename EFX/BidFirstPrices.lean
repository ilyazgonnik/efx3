import EFX.ReserveSlot

/-! The discounted ordinary roles and the supporting prices for the first crossing. -/
noncomputable section
namespace EFX.Board.BidFirst
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j : ι}

def net (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (u : ι) :=
  P.surplus q t h u + if u ∈ P.G ∧ X u = some false then a else 0

def rate (q : ℕ) (t : ℝ) (X : ι → Jump.Pick) (a : ℝ) (u : ι) :=
  if X u = some false then (q : ℝ) - a else q+t

def height (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (u : ι) :=
  if u ∈ P.G ∧ X u ≠ none then ⌈h-rate q t X a u⌉₊ else 0

def bcount (P : Board ι) (q : ℕ) (X : ι → Jump.Pick) (u : ι) :=
  Jump.b P.G q u (X u)

def cost (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) :=
  (P.Gᶜ \ owners X).card * ⌈h⌉₊ + ∑ u, height P q t h X a u

structure Support (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) : Prop where
  disc : 0 ≤ a
  slack : ∀ u ∈ P.G, X u ≠ some false →
    (q : ℝ)*(P.rho u-1)+a ≤ P.surplus q t h u
  lower : ∀ u ∉ P.G, 1+((q : ℝ)-1)*P.rho u-P.surplus q t h u ≤ (q : ℝ)-a

variable {u v : ι}

omit [DecidableEq ι] in
theorem rhoF (f : u ∉ P.G) : P.rho u ≤ 1 := (P.rho_le u).trans (P.outside f).le

omit [DecidableEq ι] in
theorem rhoG (g : u ∈ P.G) : 1 ≤ P.rho u := (P.one_R u).trans (P.rho_in g).ge

theorem netF (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (f : u ∉ P.G) :
    net P q t h X a u = P.surplus q t h u := by simp [net,f]

theorem netC (P : Board ι) (q : ℕ) (t h : ℝ) (a : ℝ) (c : X u = none) :
    net P q t h X a u = P.surplus q t h u := by simp [net,c]

theorem netOrd (E : P.Event q t h X i j r) (a : ℝ) (f : u ∉ P.G) (n : X u ≠ none) :
    net P q t h X a u = 0 := by
  have e := E.choice u
  rw [netF _ _ _ _ _ f]
  cases eq : X u with
  | none => exact (n eq).elim
  | some z =>
    rw [eq] at e
    cases z
    · rw [lower_eq e,P.outside f]
      ring
    exact (f e.2.2).elim

theorem netTitle (E : P.Event q t h X i j r) (a : ℝ) (c : X u = none) :
    h + net P q t h X a u = P.K u := by
  have e := E.choice u
  rw [c] at e
  rw [netC P q t h a c,title_eq e]; ring

theorem netGate (E : P.Event q t h X i j r) (a : ℝ) :
    h + net P q t h X a j = P.K j := by
  rw [netOrd E a E.outside (by simp [E.ordinary]),E.tie,add_zero]

theorem netG (E : P.Event q t h X i j r) (a : ℝ) (g : u ∈ P.G) (n : X u ≠ none) :
    (bcount P q X u : ℝ) * P.rho u = rate q t X a u + net P q t h X a u := by
  have e := E.choice u
  cases eq : X u with
  | none => exact (n eq).elim
  | some z =>
    rw [eq] at e
    cases z
    · simp [rate,bcount,net,eq,g,Jump.b,lower_eq e,P.rho_in g]
      ring
    · simp [rate,bcount,net,eq,g,Jump.b,upper_eq e,P.rho_in g]

theorem b_bounds (g : u ∈ P.G) (n : X u ≠ none) (q : ℕ) :
    q ≤ bcount P q X u ∧ bcount P q X u ≤ q+1 := by
  cases eq : X u with
  | none => exact (n eq).elim
  | some z => cases z <;> simp [bcount,Jump.b,g,eq]

theorem height_own (E : P.Event q t h X i j r) (a : ℝ) (g : u ∈ P.G) (n : X u ≠ none) :
    h + net P q t h X a u ≤
      (height P q t h X a u : ℝ) + (bcount P q X u : ℝ)*P.rho u := by
  rw [netG E a g n,height,if_pos ⟨g,n⟩]
  linarith only [Nat.le_ceil (h-rate q t X a u)]

theorem height_min (g : u ∈ P.G) (n : X u ≠ none)
    (pos : 0 < height P q t h X a u) :
    (height P q t h X a u : ℝ) + rate q t X a u < h+1 := by
  rw [height,if_pos ⟨g,n⟩] at pos ⊢
  linarith only [Nat.ceil_lt_add_one (Nat.ceil_pos.mp pos).le]

namespace Support
variable (C : Support P q t h X a)
include C

theorem more (u : ι) : P.surplus q t h u ≤ net P q t h X a u := by
  unfold net
  apply le_add_of_nonneg_right
  split
  · exact C.disc
  · exact le_rfl

theorem nn (u : ι) : 0 ≤ net P q t h X a u :=
  (P.surplus_nn q t h u).trans (C.more u)

theorem floor (E : P.Event q t h X i j r) (u : ι) :
    (q : ℝ) * P.R u ≤ h + net P q t h X a u := by
  linarith only [E.book.base_le,P.surplusB q t h u,C.more u]

theorem title (u : ι) : P.K u ≤ h + net P q t h X a u := by
  linarith only [P.surplusC q t h u,C.more u]

theorem lowG (g : u ∈ P.G) :
    (q : ℝ) * P.rho u ≤ q - a + net P q t h X a u := by
  by_cases e : X u = some false
  · have b := P.surplusB q t h u
    rw [← P.rho_in g] at b
    rw [net,if_pos ⟨g,e⟩]
    linarith
  linarith only [C.slack u g e,C.more u]

theorem priceG (g : u ∈ P.G) (b : v ∈ P.G) (n : X v ≠ none) :
    (bcount P q X v : ℝ)*P.rho u ≤ rate q t X a v + net P q t h X a u := by
  cases e : X v with
  | none => exact (n e).elim
  | some z =>
    cases z
    · simpa [bcount,Jump.b,rate,b,e] using C.lowG g
    · simp [bcount,Jump.b,rate,b,e,P.rho_in g]
      linarith only [P.surplusU q t h u,C.more u]

theorem priceF (E : P.Event q t h X i j r)
    (f : u ∉ P.G) (b : v ∈ P.G) (n : X v ≠ none) :
    1 + ((bcount P q X v : ℝ)-1)*P.rho u ≤ rate q t X a v + net P q t h X a u := by
  cases e : X v with
  | none => exact (n e).elim
  | some z =>
    cases z
    · simp [bcount,Jump.b,rate,b,e]
      linarith only [C.lower u f,C.more u]
    · simp [bcount,Jump.b,rate,b,e]
      linarith only [C.nn u,E.premium,mul_le_mul_of_nonneg_left (rhoF f) (Nat.cast_nonneg q (α := ℝ))]

end Support
end EFX.Board.BidFirst
