import EFX.MinimalRise
import EFX.MinimalPlan

/-! Protection of the outside positions, including the negative bid offset. -/
noncomputable section
namespace EFX.Board.Minimal
open Dense BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r y d M n : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j b u v : ι}
variable {B : ι → ℕ} {C Z V : Finset ι} {π σ : ι → ℝ}

variable {x : ι → ℕ} {U : Finset ι} {m z e : ℕ} {l w : ℝ}

omit [DecidableEq ι] in
theorem add_a (P : Board ι) (u : ι) (A : Bundle) (n : ℕ) :
    BidFirst.bill P u (A + parcel n 0) = BidFirst.bill P u A + n := by
  simp [BidFirst.bill,parcel]
  ring

namespace Rise
variable (R : Rise P q t h X i j r a B C π σ y d β)
include R

theorem bigH : 1 ≤ h := P.unit.trans R.toEvent.floor

theorem title (u : ι) : P.K u ≤ h + σ u := by
  have l : P.surplus q t h u ≤ net P q t h X a u := by
    unfold net
    apply le_add_of_nonneg_right
    split
    · exact R.disc_nn
    exact le_rfl
  linarith only [P.surplusC q t h u,l,R.more u]

theorem f_title_safe (m : ℕ) (u : ι) (n : ℕ) (hn : n ≤ m+1) :
    Safe P u (start h m + σ u) (cb 0 + parcel n 0) := by
  unfold Safe start
  rw [add_a,cb_bill,Nat.cast_zero,zero_mul,zero_add]
  have le : (n : ℝ) ≤ m+1 := by exact_mod_cast hn
  constructor
  · linarith only [P.one_R u,le,R.title u]
  intro p hp
  rcases BidFirst.labels.cover p with rfl|rfl|rfl
  · simp [row]
    linarith only [le,R.title u]
  · simp [cb,BidFirst.labels.snd,parcel] at hp
  simp [row]
  linarith only [le,R.bigH,R.nn u]

theorem g_safe (g : v ∈ P.G) (u : ι) {c : ℝ} (j : ℕ)
    (base : h + σ u ≤ c) (le : 0 < j → (j : ℝ) + π v + σ u ≤ c + 1) :
    Safe P u c (activeBase B C v + parcel j 0) := by
  cases j with
  | zero => simpa using (R.bare u v g).mono base
  | succ n =>
    apply (R.step u v g n).mono
    have e := le (Nat.succ_pos _)
    rw [Nat.cast_succ] at e
    linarith only [e]

theorem g_pair (I : Window P.G π l w x) (lo : h ≤ l) (gu : u ∈ P.G) (gv : v ∈ P.G) :
    Safe P u (BidFirst.bill P u (activeBase B C u + parcel (x u) 0))
      (activeBase B C v + parcel (x v) 0) := by
  rw [add_a,R.own u gu]
  apply R.g_safe gv
  · linarith only [lo,I.floor u gu]
  intro p
  linarith only [I.pair u gu v gv p]

theorem g_ceiling (I : Window P.G π l w x) (lo : h ≤ w) (u : ι) (gv : v ∈ P.G) :
    Safe P u (w + σ u) (activeBase B C v + parcel (x v) 0) := by
  apply R.g_safe gv _ _ (add_le_add_right lo _)
  intro p
  linarith only [I.ceil v gv p]

theorem short_title (f : u ∉ P.G) (nz : 0 < z) (cap : n + z ≤ m + 1) :
    Safe P u (start h m + σ u) (cb z + parcel n 0) := by
  have eq : (n : ℝ) + z ≤ m + 1 := by exact_mod_cast cap
  have p : (1 : ℝ) ≤ z := by exact_mod_cast nz
  have e := mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr (rhoF f))
  unfold Safe start
  rw [add_a,cb_bill]
  constructor
  · linarith only [R.title u,eq,e,P.one_R u,rhoF f]
  intro k hk
  rcases BidFirst.labels.cover k with rfl|rfl|rfl
  · simp [row]
    linarith only [R.title u,eq,e,rhoF f]
  · simp [row]
    linarith only [R.title u,eq,e]
  simp [row]
  linarith only [R.nn u,R.bigH,eq,e,rhoF f]

theorem short_G (m : ℕ) (g : v ∈ P.G) (f : u ∉ P.G)
    (win : (y : ℝ)*P.rho u = d + β + σ u)
    (j : ℕ) (le : 0 < j → (j : ℝ) + π v < (M0 h m : ℝ) + 1)
    (small : a < 1) :
    Safe P u ((M0 h m : ℝ)+β+σ u) (activeBase B C v + parcel j 0) := by
  have pay : start h m + σ u ≤ (M0 h m : ℝ)+β+σ u :=
    add_le_add_right (R.offset m).1 _
  by_cases z : j = 0
  · subst j
    simp
    apply (R.bare u v g).mono
    unfold start at pay
    linarith only [pay,Nat.cast_nonneg m (α := ℝ)]
  have p := le (Nat.pos_of_ne_zero z)
  by_cases c : v ∈ C
  · rw [activeBase,if_pos c]
    have lt : (j : ℝ) + B v < m + (1+1) := by
      have q := (R.gap m).2
      unfold start at q
      linarith only [p,R.mixed v c,q]
    have l : j + B v ≤ m + 1 := by
      have : j + B v < m + (1+1) := by exact_mod_cast lt
      omega
    apply Safe.mono _ pay
    by_cases k : B v = 0
    · rw [k] at l ⊢
      exact R.f_title_safe m u j (by omega)
    exact R.short_title f (Nat.pos_of_ne_zero k) l
  obtain ⟨b,cost⟩ := R.ordinary v g c
  have cap : (j : ℝ) + B v ≤ (M0 h m : ℝ)+1 := by
    have eq : (j : ℝ) + B v < (M0 h m : ℝ) + 1 + 1 := by linarith only [small,p,cost]
    have e : j + B v < M0 h m + 1 + 1 := by exact_mod_cast eq
    exact_mod_cast Nat.le_of_lt_succ e
  have e : (y : ℝ) + 1 ≤ B v := by exact_mod_cast R.small.trans_le b
  have w : (d : ℝ) ≤ y := by exact_mod_cast R.le_y
  have k := mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr (rhoF f))
  have eq : activeBase B C v + parcel j 0 = ab j (B v) := by
    simp [activeBase,c,ab,triple,add_comm]
  rw [eq]
  apply ab_safe
  · intro _
    linarith only [k,cap,w,win,rhoF f]
  linarith only [k,cap,w,win]

end Rise
end EFX.Board.Minimal

