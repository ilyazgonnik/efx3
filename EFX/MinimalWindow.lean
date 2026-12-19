import EFX.BidFirstMain
import EFX.BidFirstQueue

/-! Interpolation of the G heights between two prices. -/
noncomputable section
namespace EFX.Board.Minimal
open Dense BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r y d M n : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j b u v : ι}
variable {B : ι → ℕ} {C Z V : Finset ι} {π σ : ι → ℝ}


def amount (G : Finset ι) (π : ι → ℝ) (s : ℝ) := ∑ u ∈ G, ⌈s - π u⌉₊

structure Window (G : Finset ι) (π : ι → ℝ) (l w : ℝ) (x : ι → ℕ) : Prop where
  floor : ∀ u ∈ G, l ≤ (x u : ℝ) + π u
  ceil : ∀ u ∈ G, 0 < x u → (x u : ℝ) + π u < w + 1
  pair : ∀ u ∈ G, ∀ v ∈ G, 0 < x v → (x v : ℝ) + π v ≤ (x u : ℝ) + π u + 1

variable {G : Finset ι} {l w : ℝ} {x : ι → ℕ}

theorem exact_window (G : Finset ι) (π : ι → ℝ) (s : ℝ) :
    Window G π s s (fun u => ⌈s - π u⌉₊) := by
  have lo (u : ι) : s ≤ (⌈s - π u⌉₊ : ℝ) + π u := by linarith only [Nat.le_ceil (s - π u)]
  have hi (u : ι) (p : 0 < ⌈s - π u⌉₊) : (⌈s - π u⌉₊ : ℝ) + π u < s + 1 := by
    linarith only [Nat.ceil_lt_add_one (Nat.ceil_pos.mp p).le]
  exact ⟨fun u _ => lo u, fun u _ => hi u,
    fun u _ v _ p => (hi v p).le.trans (add_le_add_right (lo u) _)⟩

theorem amount_mono (G : Finset ι) (π : ι → ℝ) (f : l ≤ w) : amount G π l ≤ amount G π w :=
  Finset.sum_le_sum fun _ _ => Nat.ceil_mono (sub_le_sub_right f _)

theorem Window.step (W : Window G π l w x) (b : ι) (_g : b ∈ G)
    (under : (x b : ℝ) + π b < w)
    (low : ∀ u ∈ G, (x b : ℝ) + π b ≤ (x u : ℝ) + π u) :
    Window G π l w (fun u => x u + flag {b} u) := by
  constructor
  · intro u h
    simp only [Nat.cast_add]
    linarith only [W.floor u h,Nat.cast_nonneg (flag {b} u) (α := ℝ)]
  · intro u h p
    by_cases e : u = b
    · subst u
      simp [flag]
      linarith
    simp [flag,e] at p ⊢
    exact W.ceil u h p
  · intro u h v k p
    have md : (x u : ℝ) + π u ≤ ((x u + flag {b} u : ℕ) : ℝ) + π u := by
      gcongr
      omega
    by_cases e : v = b
    · subst v
      rw [show flag {b} b = 1 by simp [flag],Nat.cast_add,Nat.cast_one]
      linarith only [low u h,md]
    have z : flag {b} v = 0 := by simp [flag,e]
    rw [z,add_zero] at p ⊢
    exact (W.pair u h v k p).trans (add_le_add_right md _)

theorem interpolate (lg : l ≤ w) (low : amount G π l ≤ n) (high : n ≤ amount G π w) :
    ∃ x, Window G π l w x ∧ (∑ u ∈ G, x u) = n := by
  induction n,low using Nat.le_induction with
  | base =>
    have W := exact_window G π l
    exact ⟨_,⟨W.floor,fun u g p => lt_of_lt_of_le (W.ceil u g p) (add_le_add_right lg _),W.pair⟩,rfl⟩
  | succ n _ ih =>
    obtain ⟨x,W,c⟩ := ih (by omega)
    have ex : ∃ b ∈ G, (x b : ℝ) + π b < w := by
      by_contra! f
      have le : amount G π w ≤ ∑ u ∈ G, x u :=
        Finset.sum_le_sum (fun u g => Nat.ceil_le.mpr (sub_le_iff_le_add.mpr (f u g)))
      omega
    obtain ⟨i,ig,e⟩ := ex
    obtain ⟨b,bg,m⟩ := Finset.exists_min_image G (fun u => (x u : ℝ) + π u) ⟨i,ig⟩
    refine ⟨_,W.step b bg (lt_of_le_of_lt (m i ig) e) m,?_⟩
    simp [Finset.sum_add_distrib,c,flag,bg]

end EFX.Board.Minimal

