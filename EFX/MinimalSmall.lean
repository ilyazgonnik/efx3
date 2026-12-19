import EFX.MinimalQueue
import EFX.MinimalOutside

/-! The auxiliary crossing one level below d, and the protected increments of B. -/
noncomputable section
namespace EFX.Board.Minimal
open Dense BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r y d M n : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j b u v : ι}
variable {B : ι → ℕ} {C Z V : Finset ι} {π σ : ι → ℝ}

variable {x : ι → ℕ} {U : Finset ι} {m z e : ℕ} {l w : ℝ}

structure Small (P : Board ι) (d y : ℕ) (σ : ι → ℝ) (e z : ℕ) (b : ι) : Prop where
  ordinary : b ∉ P.G
  depth : e + 1 = d
  cap : z ≤ y
  meets : (e : ℝ)+σ b ≤ (z : ℝ)*P.rho b
  prev : ∀ u ∉ P.G, ((z : ℝ)-1)*P.rho u ≤ e + σ u

def frozen (P : Board ι) (h : ℝ) (m : ℕ) (β : ℝ) (σ : ι → ℝ) (u : ι) :=
  if u ∈ P.G then (M0 h m : ℝ)+β+σ u else start h m + 1 + σ u

def shape (h : ℝ) (m e z k : ℕ) (A : Bundle) : Prop :=
    (∃ w ≤ z+k, A = ab (M0 h m - e) w) ∨ (∃ w ≤ k, A = ab (M0 h m) w)

namespace Rise
variable (R : Rise P q t h X i j r a B C π σ y d β)
include R

theorem choose_small : ∃ e z b, Small P d y σ e z b := by
  classical
  let e := d-1
  have dep : e+1=d := Nat.sub_add_cancel R.step_pos
  have ee : (e : ℝ)+1 = d := by exact_mod_cast dep
  have cap : (e : ℝ) ≤ P.bidH q t h y := by linarith only [ee,R.upper,ceilGap R.toEvent]
  let K := (Finset.range (y+1)).filter (fun k => (e : ℝ) ≤ P.bidH q t h k)
  have mk : y ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self y),cap⟩
  obtain ⟨z,p,minz⟩ := Finset.exists_min_image K id ⟨y,mk⟩
  have le : z ≤ y := minz y mk
  obtain ⟨b,bf,win⟩ := R.toEvent.bidH_attained z
  refine ⟨e,z,b,bf,dep,le,?_,?_⟩
  · rw [R.outside b bf]
    linarith only [(Finset.mem_filter.mp p).2,win]
  intro u f
  rw [R.outside u f]
  by_cases zp : 0 < z
  · have lt : P.bidH q t h (z-1) < e := by
      by_contra! hi
      have t : z ≤ z-1 := minz _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (show z - 1 < y+1 by omega),hi⟩)
      omega
    have k := R.toEvent.bidH_ge (z-1) f
    rw [Nat.cast_sub zp,Nat.cast_one] at k
    linarith only [k,lt]
  rw [Nat.eq_zero_of_not_pos zp,Nat.cast_zero]
  linarith only [P.rho_pos u,P.surplus_nn q t h u,Nat.cast_nonneg e (α := ℝ)]

variable (H : Small P d y σ e z b)
include H

theorem zlarge : e ≤ z := by
  have eq := mul_le_mul_of_nonneg_left (rhoF H.ordinary) (Nat.cast_nonneg z (α := ℝ))
  have : (e : ℝ) ≤ z := by linarith only [eq,H.meets,R.nn b]
  exact_mod_cast this

theorem small_cap : e ≤ ⌈h⌉₊ := by have := R.cap; have := H.depth; omega

theorem gguard (m : ℕ) (g : u ∈ P.G) (len : n ≤ y) (k : n + e ≤ y + M) (bound : M ≤ e) :
    Safe P u (frozen P h m β σ u) (ab (M0 h m - M) n) := by
  have le : M ≤ M0 h m := bound.trans ((R.small_cap H).trans (Nat.le_add_right _ _))
  have sub : ((M0 h m - M : ℕ) : ℝ) = (M0 h m : ℝ) - M := Nat.cast_sub le
  have add : (n : ℝ)+e ≤ y+M := by exact_mod_cast k
  have loss := mul_nonneg (sub_nonneg.mpr (show (n : ℝ) ≤ y by exact_mod_cast len))
    (sub_nonneg.mpr (rhoG g))
  have dep : (e : ℝ)+1=d := by exact_mod_cast H.depth
  have paid := R.cover u g
  rw [frozen,if_pos g]
  apply ab_safe
  · intro _
    linarith only [sub,loss,dep,add,paid,R.matchH]
  linarith only [sub,loss,dep,add,paid,R.matchH,rhoG g]

theorem fguard (m : ℕ) (f : u ∉ P.G) (len : n ≤ y) (pos : 0 < n)
    (k : M = e ∨ (M = 0 ∧ n+z ≤ y)) :
    Safe P u (frozen P h m β σ u) (ab (M0 h m - M) n) := by
  have le : M ≤ M0 h m := by
    unfold M0
    have := R.small_cap H
    omega
  have sub : ((M0 h m - M : ℕ) : ℝ) = (M0 h m : ℝ) - M := Nat.cast_sub le
  have dep : (e : ℝ)+1=d := by exact_mod_cast H.depth
  have pay : ((n : ℝ)-1)*P.rho u ≤ (M : ℝ)+1-(⌈h⌉₊-h)+σ u := by
    have bd := R.toEvent.bidH_ge (n-1) f
    rw [Nat.cast_sub pos,Nat.cast_one] at bd
    rw [R.outside u f]
    rcases k with eq|⟨eq,add⟩
    · rw [eq]
      have inc := (R.toEvent.bidH_inc (show n-1 ≤ y-1 by omega)).1
      linarith only [inc,bd,R.lower,dep]
    rw [eq,Nat.cast_zero]
    have inc := (R.toEvent.bidH_inc (show n-1+z ≤ y-1 by omega)).1
    have meets : (e : ℝ) ≤ P.bidH q t h z := by
      have p := H.meets
      rw [R.outside b H.ordinary] at p
      linarith only [p,R.toEvent.bidH_ge z H.ordinary]
    linarith only [R.toEvent.bidH_superadd (n-1) z,inc,meets,R.lower,dep,bd]
  rw [frozen,if_neg f]
  simp only [M0,Nat.cast_add,start] at sub ⊢
  apply ab_safe
  · intro _
    linarith only [sub,pay,rhoF f]
  linarith only [sub,pay]

theorem work (m : ℕ) (F : Finset ι) (live : F.Nonempty) (side : ∀ u ∈ F, u ∉ P.G) :
    Work P F (shape h m e z) (frozen P h m β σ) (y-z) := by
  refine ⟨live,side,?_,?_,?_,?_⟩
  · rintro k _ _ (⟨p,hh,rfl⟩|⟨p,hh,rfl⟩)
    · exact Or.inl ⟨p,by omega,rfl⟩
    exact Or.inr ⟨p,by omega,rfl⟩
  · rintro k _ _ (⟨p,hh,rfl⟩|⟨p,hh,rfl⟩)
    · exact Or.inl ⟨p+1,by omega,ab_step _ _⟩
    exact Or.inr ⟨p+1,by omega,ab_step _ _⟩
  · rintro k _ _ (⟨p,hh,rfl⟩|⟨p,hh,rfl⟩) <;> simp [ab,BidFirst.labels.thd]
  rintro k lt _ (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩) u _
  · rw [ab_step]
    by_cases g : u ∈ P.G
    · exact R.gguard H m g (by omega) (by omega) le_rfl
    exact R.fguard H m g (by omega) (Nat.succ_pos _) (Or.inl rfl)
  rw [ab_step]
  have := R.zlarge H
  by_cases g : u ∈ P.G
  · exact R.gguard H m (M := 0) g (by omega) (by omega) (Nat.zero_le _)
  exact R.fguard H m (M := 0) g (by omega) (Nat.succ_pos _) (Or.inr ⟨rfl,by omega⟩)

end Rise
end EFX.Board.Minimal

