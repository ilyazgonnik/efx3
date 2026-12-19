import EFX.MinimalReady
import EFX.MinimalSmall

/-! Reconstructing the middle placements using the earlier bidder. -/
noncomputable section
namespace EFX.Board.Minimal
open Dense BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r y d M n : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j b u v : ι}
variable {B : ι → ℕ} {C Z V : Finset ι} {π σ : ι → ℝ}

variable {x : ι → ℕ} {U : Finset ι} {m z e : ℕ} {l w : ℝ}

namespace Rise
variable (R : Rise P q t h X i j r a B C π σ y d β)
include R


variable (H : Small P d y σ e z b) (T : Roster P q t h X a b Z)
variable (neg : β < 0) (out : b ∉ V) (W : Window P.G π (stop h m a β) (stop h m a β) x)
include H T neg out W
local notation "Y" => plan P B C h m b Z (P.Gᶜ ∩ Z) V z e x

theorem central_floor (u : ι) :
    (M0 h m : ℝ) ≤ BidFirst.bill P u (Y u) ∧
    (u ∉ P.G → (M0 h m : ℝ) + σ u ≤ BidFirst.bill P u (Y u)) ∧
    (u ∉ (P.Gᶜ \ Z) \ V → frozen P h m β σ u ≤ BidFirst.bill P u (Y u)) := by
  by_cases g : u ∈ P.G
  · rw [plan,if_pos g,add_a,R.own u g,frozen,if_pos g]
    have le := W.floor u g
    have lower := R.stop_paid m g
    have l := R.mid_ge m
    rw [R.stop_neg neg m] at le
    refine ⟨?_,fun f => (f g).elim,?_⟩
    · rw [R.stop_neg neg m] at lower
      linarith only [le,lower]
    intro _; linarith only [le,l]
  rw [frozen,if_neg g]
  by_cases c : u ∈ Z
  · rw [R.title_bill T g c,show flag (P.Gᶜ ∩ Z) u = 1 by simp [flag,g,c],Nat.cast_one]
    exact ⟨by linarith only [(R.gap m).2,R.nn u],
      fun _ => add_le_add_right (R.gap m).2.le _,fun _ => le_rfl⟩
  by_cases k : u = b
  · subst u
    have cap : e ≤ ⌈h⌉₊+m := (R.small_cap H).trans (Nat.le_add_right _ _)
    rw [plan,if_neg g,if_neg c,if_pos rfl,show flag V b = 0 by simp [flag,out],add_zero,
      ab_bill,Nat.cast_sub cap]
    have floor : (M0 h m : ℝ)+σ b ≤ ((⌈h⌉₊+m : ℕ) : ℝ) - e + (z : ℝ)*P.rho b := by
      unfold M0
      linarith only [H.meets]
    refine ⟨by linarith only [floor,R.nn b],fun _ => floor,?_⟩
    simp [g,c,out]
  rw [R.pure_bill T g c k]
  have p := Nat.cast_nonneg (flag V u) (α := ℝ)
  refine ⟨by linarith only [p,R.nn u],fun _ => by linarith only [p],?_⟩
  intro bad
  have mem : u ∈ V := by simpa [g,c] using bad
  rw [show flag V u = 1 by simp [flag,mem],Nat.cast_one]
  linarith only [(R.gap m).1]

theorem central_safe (u v : ι) : Safe P u (BidFirst.bill P u (Y u)) (Y v) := by
  have own := R.central_floor H T neg out W u
  conv => arg 4; rw [plan]
  by_cases gv : v ∈ P.G
  · rw [if_pos gv]
    have hle : h ≤ stop h m a β := le_trans (by simp [start]) (R.pre m)
    by_cases gu : u ∈ P.G
    · rw [plan,if_pos gu]
      exact R.g_pair W hle gu gv
    exact (R.g_ceiling W hle u gv).mono
      ((add_le_add_right (min_le_left _ _) _).trans (own.2.1 gu))
  rw [if_neg gv]
  by_cases c : v ∈ Z
  · rw [if_pos c]
    apply (R.f_title_safe m u _ (Nat.add_le_add_left (flag_le _ _) _)).mono
    by_cases gu : u ∈ P.G
    · have p := W.floor u gu
      rw [plan,if_pos gu,add_a,R.own u gu]
      linarith only [p,R.pre m]
    exact (add_le_add_right (R.gap m).1 _).trans (own.2.1 gu)
  rw [if_neg c]
  by_cases k : v = b
  · subst v
    rw [if_pos rfl,show flag V b = 0 by simp [flag,out],add_zero]
    by_cases gu : u ∈ P.G
    · exact (R.gguard H m gu H.cap (Nat.add_le_add_right H.cap _) le_rfl).mono
        (own.2.2 (by simp [gu]))
    have cap : e ≤ ⌈h⌉₊+m := (R.small_cap H).trans (Nat.le_add_right _ _)
    apply Safe.mono _ (own.2.1 gu)
    apply ab_safe
    · intro _
      rw [Nat.cast_sub cap]
      unfold M0
      linarith only [H.prev u gu,rhoF gu]
    rw [Nat.cast_sub cap]
    unfold M0
    linarith only [H.prev u gu]
  rw [if_neg k]
  apply a_safe
  change ((M0 h m + flag V v : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add]
  exact add_le_add own.1 (by exact_mod_cast flag_le V v)

theorem central : ∃ Y', supply Y' = supply Y + parcel (y-z) 1 ∧
    ∀ u v, Safe P u (BidFirst.bill P u (Y' u)) (Y' v) := by
  have p : ((P.Gᶜ \ Z) \ V).Nonempty := ⟨b,Finset.mem_sdiff.mpr ⟨T.pos,out⟩⟩
  have side : ∀ u ∈ (P.Gᶜ \ Z) \ V, u ∉ P.G :=
    fun _ f => Finset.mem_compl.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp f).1).1
  apply (R.work H m _ p side).finish
  refine ⟨fun u => (R.central_floor H T neg out W u).2.2,R.central_safe H T neg out W,?_⟩
  intro u f
  have g := side u f
  obtain ⟨w,nv⟩ := Finset.mem_sdiff.mp f
  have c := (Finset.mem_sdiff.mp w).2
  rw [plan,if_neg g,if_neg c,show flag V u = 0 by simp [flag,nv],add_zero]
  by_cases k : u = b
  · rw [if_pos k]
    exact Or.inl ⟨z,by omega,rfl⟩
  rw [if_neg k]
  exact Or.inr ⟨0,le_rfl,rfl⟩

end Rise
end EFX.Board.Minimal

