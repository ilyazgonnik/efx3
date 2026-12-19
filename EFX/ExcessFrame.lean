import EFX.ExcessSeats

noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Z A B : Finset ι} {Y : Allocation ι}

def combine (P : Board ι) (Y F : Allocation ι) : Allocation ι :=
  fun v => if v ∈ P.G then Y v else F v

theorem mass (P : Board ι) (Y F : Allocation ι) (g : Good) :
    supply (combine P Y F) g = (∑ v ∈ P.G, Y v g) + ∑ v ∈ P.Gᶜ, F v g := by
  rw [supply,← Finset.sum_add_sum_compl P.G]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [combine,if_pos hi]
  exact Finset.sum_congr rfl fun i hi => by rw [combine,if_neg (Finset.mem_compl.mp hi)]

/-- A completed collection of F roles. A final correction can put one
additional B on the distinguished position while replacing a C companion. -/
structure Frame (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (w y k : ℕ) (d : ι) (Z A B : Finset ι) : Prop extends
      Seats P q t h X a d Z A B, Probe P q t h w y d where
  cap : k ≤ w
  step : k = y ∨ (k = y+1 ∧ 0 < y ∧ P.bidH q t h y ≤ P.bidD q t h w ∧
    A.card + B.card = (P.Gᶜ ∩ owners X).card)

namespace Frame
def base (_F : Frame P q t h X a w y k d Z A B) :=
  slot h (P.bidD q t h w) k d Z A B

variable (F : Frame P q t h X a w y k d Z A B)
include F

theorem inc : y ≤ k := by rcases F.step with e|⟨e,_⟩ <;> omega

theorem floor (E : P.Event q t h X i j r) (D : Window P q t h X a w)
    (f : u ∉ P.G) : h + P.surplus q t h u ≤ BidFirst.bill P u (F.base u) := by
  rw [base,slot]
  by_cases c : u ∈ Z
  · have eq := F.entitled u c
    rw [netF _ _ _ _ _ f] at eq
    rw [if_pos c,pair_bill,eq]
    exact le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (P.rho_pos u).le))
  rw [if_neg c]
  by_cases eq : u = d
  · subst u
    rw [if_pos rfl,ab_bill]
    have own := F.toProbe.reaches E D
    rw [ab_bill] at own
    exact own.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by exact_mod_cast F.inc) (P.rho_pos d).le))
  have zero := F.free u f c eq
  rw [netF _ _ _ _ _ f] at zero
  rw [if_neg eq,ab_bill,zero,Nat.cast_zero,zero_mul,add_zero,add_zero]
  exact Nat.le_ceil h

theorem fixed (f : u ∉ P.G) (nd : u ≠ d)
    (complete : A.card+B.card = (P.Gᶜ ∩ owners X).card) :
    (⌈h⌉₊ : ℝ) + P.surplus q t h u ≤ BidFirst.bill P u (F.base u) ∨
      h + P.surplus q t h u + P.rho u ≤ BidFirst.bill P u (F.base u) := by
  rw [base,slot]
  by_cases c : u ∈ Z
  · have eq := F.entitled u c
    rw [netF _ _ _ _ _ f] at eq
    rw [if_pos c,pair_bill,eq]
    right
    rcases F.toSeats.full complete f c with mem|mem
    · have val : (flag A u : ℝ) = 1 := by simp [flag,mem]
      rw [val]
      linarith only [rhoF f,mul_nonneg (Nat.cast_nonneg (flag B u) (α := ℝ)) (P.rho_pos u).le]
    have val : (flag B u : ℝ) = 1 := by simp [flag,mem]
    rw [val]
    linarith only [Nat.cast_nonneg (flag A u) (α := ℝ)]
  have zero := F.free u f c nd
  rw [netF _ _ _ _ _ f] at zero
  rw [if_neg c,if_neg nd,ab_bill,zero,Nat.cast_zero,zero_mul,add_zero,add_zero]
  exact Or.inl le_rfl

theorem simple (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (nd : v ≠ d) (u : ι) : Safe P u (h + net P q t h X a u) (F.base v) := by
  rw [base,slot]
  by_cases c : v ∈ Z
  · rw [if_pos c]
    apply pair_safe (S.one E _) (S.title _)
    by_cases x : v ∈ A
    · have e : v ∉ B := Finset.disjoint_left.mp F.split x
      simp [flag,x,e]
    rw [flag,if_neg x,zero_add]
    exact flag_le _ _
  rw [if_neg c,if_neg nd]
  exact a_safe (by linarith only [ceilGap E,S.nn u])

theorem side (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (D : Window P q t h X a w) (g : u ∈ P.G) (v : ι) :
    Safe P u (h + net P q t h X a u) (F.base v) := by
  by_cases eq : v = d
  · rw [eq,base,slot,if_neg F.openD,if_pos rfl]
    exact mixed_G E D g F.cap
  exact F.simple E S eq u

theorem internal (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (D : Window P q t h X a w) (f : u ∉ P.G) (v : ι) :
    Safe P u (BidFirst.bill P u (F.base u)) (F.base v) := by
  by_cases eq : v = d
  · rw [eq,show F.base d = ab (⌈h⌉₊ - P.bidD q t h w) k by
      rw [base,slot,if_neg F.openD,if_pos rfl]]
    rcases F.step with sy|⟨sy,pos,lt,all⟩
    · subst k
      exact (F.toProbe.mixed_F E D f).mono (F.floor E D f)
    subst k
    apply F.toProbe.extra_F E D f pos lt
    by_cases e : u = d
    · right; right
      refine ⟨e,?_⟩
      rw [base,slot,e,if_neg F.openD,if_pos rfl]
    exact (F.fixed f e all).imp_right Or.inl
  have b := F.simple E S eq u
  rw [netF _ _ _ _ _ f] at b
  exact b.mono (F.floor E D f)

end Frame
end EFX.Board.Selection.Excess
