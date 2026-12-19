import EFX.MinimalOutside

/-! Ordinary checkpoints and the intervening outside increments. -/
noncomputable section
namespace EFX.Board.Minimal
open Dense BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r y d M n : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j b u v : ι}
variable {B : ι → ℕ} {C Z V : Finset ι} {π σ : ι → ℝ}

variable {x : ι → ℕ} {U : Finset ι} {m z e : ℕ} {l w : ℝ}

structure Ready (P : Board ι) (h a β : ℝ) (π : ι → ℝ) (m : ℕ)
    (b : ι) (Z U V : Finset ι) (l w : ℝ) (x : ι → ℕ) : Prop where
  window : Window P.G π l w x
  hmin : start h m ≤ l
  order : l ≤ w
  hmax : w ≤ start h m + 1
  title : U = P.Gᶜ ∩ Z ∨ (w ≤ start h m ∧ V = ∅)
  other : w ≤ (M0 h m : ℝ) ∨ (P.Gᶜ \ Z).erase b ⊆ V
  pure : V.Nonempty → stop h m a β ≤ l ∧ (0 ≤ β ∨ b ∈ V)
  early : b ∉ V → w ≤ mid h m a β
  late : b ∈ V → mid h m a β ≤ l ∧ V = P.Gᶜ \ Z

namespace Rise
variable (R : Rise P q t h X i j r a B C π σ y d β)
variable (T : Roster P q t h X a b Z) (win : (y : ℝ)*P.rho b = d + β + σ b)
variable (W : Ready P h a β π m b Z U V l w x)
include R
local notation "Y" => plan P B C h m b Z U V y d x

theorem mixed_bill (T : Roster P q t h X a b Z)
    (win : (y : ℝ)*P.rho b = d + β + σ b) (m : ℕ) (U V : Finset ι) (x : ι → ℕ) :
    BidFirst.bill P b (plan P B C h m b Z U V y d x b) =
      (M0 h m : ℝ) + β + flag V b + σ b := by
  rw [plan,if_neg T.outside,if_neg T.openD,if_pos rfl,ab_bill,Nat.cast_sub
    (show d ≤ ⌈h⌉₊+m+flag V b by have := R.cap; omega),win]
  simp only [M0,Nat.cast_add]
  ring

theorem title_bill (T : Roster P q t h X a b Z) (f : u ∉ P.G) (c : u ∈ Z)
    (m : ℕ) (U V : Finset ι) (z e : ℕ) (x : ι → ℕ) :
    BidFirst.bill P u (plan P B C h m b Z U V z e x u) =
      start h m + flag U u + σ u := by
  rw [plan,if_neg f,if_pos c,add_a,cb_bill,← T.entitled u c,← R.outside_net f]
  simp [start]
  ring

theorem pure_bill (T : Roster P q t h X a b Z) (f : u ∉ P.G) (c : u ∉ Z)
    (ne : u ≠ b) (m : ℕ) (U V : Finset ι) (z e : ℕ) (x : ι → ℕ) :
    BidFirst.bill P u (plan P B C h m b Z U V z e x u) =
      (M0 h m : ℝ) + flag V u + σ u := by
  rw [plan,if_neg f,if_neg c,if_neg ne,ab_bill,R.outside_net f,T.free u f c ne]
  simp [M0]

include T W
theorem other_bill (f : u ∉ P.G) (ne : u ≠ b) :
    w + σ u ≤ BidFirst.bill P u (Y u) ∧
    (V.Nonempty → (M0 h m : ℝ) ≤ BidFirst.bill P u (Y u)) ∧
    (b ∈ V → start h m + 1 + σ u ≤ BidFirst.bill P u (Y u)) := by
  by_cases c : u ∈ Z
  · rw [R.title_bill T f c]
    rcases W.title with rfl|⟨t,v⟩
    · rw [show flag (P.Gᶜ ∩ Z) u = 1 by simp [flag,f,c],Nat.cast_one]
      exact ⟨add_le_add_right W.hmax _,fun _ => by linarith only [(R.gap m).2,R.nn u],
        fun _ => le_rfl⟩
    subst V
    simp [flag]
    split <;> linarith
  rw [R.pure_bill T f c ne]
  have m' : u ∈ P.Gᶜ \ Z := by simp [f,c]
  have le := Nat.cast_nonneg (flag V u) (α := ℝ)
  refine ⟨?_,fun _ => by linarith only [le,R.nn u],?_⟩
  · rcases W.other with h|h
    · linarith only [h,le]
    rw [show flag V u = 1 by simp [flag,h (Finset.mem_erase.mpr ⟨ne,m'⟩)],Nat.cast_one]
    linarith only [W.hmax,(R.gap m).1]
  intro mem
  rw [show flag V u = 1 by simp [flag,(W.late mem).2,m'],Nat.cast_one]
  linarith only [(R.gap m).1]

include win
theorem regular_floor (u : ι) :
    start h m + σ u ≤ BidFirst.bill P u (Y u) ∧
    (V.Nonempty → (M0 h m : ℝ) ≤ BidFirst.bill P u (Y u)) ∧
    (b ∈ V → (if u ∈ P.G then (M0 h m : ℝ) + β else start h m + 1) + σ u ≤
      BidFirst.bill P u (Y u)) := by
  by_cases g : u ∈ P.G
  · rw [if_pos g,plan,if_pos g,add_a,R.own u g]
    have floor := W.window.floor u g
    refine ⟨by linarith only [W.hmin,floor],?_,?_⟩
    · intro f; linarith only [floor,(W.pure f).1,R.stop_paid m g]
    intro v; linarith only [floor,(W.late v).1,R.mid_ge m]
  rw [if_neg g]
  by_cases e : u = b
  · subst u
    rw [R.mixed_bill T win]
    have k := Nat.cast_nonneg (flag V b) (α := ℝ)
    refine ⟨by linarith only [k,(R.offset m).1],?_,?_⟩
    · intro p
      rcases (W.pure p).2 with neg|mem
      · linarith only [neg,R.nn b,k]
      rw [show flag V b = 1 by simp [flag,mem],Nat.cast_one]
      linarith only [(R.gap m).2,(R.offset m).1,R.nn b]
    intro mem
    rw [show flag V b = 1 by simp [flag,mem],Nat.cast_one]
    linarith only [(R.offset m).1]
  have o := R.other_bill T W g e
  exact ⟨(add_le_add_right (W.hmin.trans W.order) _).trans o.1,o.2⟩

theorem regular_G (u : ι) (gv : v ∈ P.G) :
    Safe P u (BidFirst.bill P u (Y u)) (Y v) := by
  rw [show Y v = activeBase B C v + parcel (x v) 0 by simp [plan,gv]]
  have low : h ≤ w := by
    have e := W.hmin.trans W.order
    unfold start at e
    linarith only [e,Nat.cast_nonneg m (α := ℝ)]
  by_cases g : u ∈ P.G
  · rw [plan,if_pos g]
    exact R.g_pair W.window (le_trans (by simp [start]) W.hmin) g gv
  by_cases e : u = b
  · subst u
    rw [R.mixed_bill T win]
    by_cases p : b ∈ V
    · rw [show flag V b = 1 by simp [flag,p],Nat.cast_one]
      exact (R.g_ceiling W.window low b gv).mono (by linarith only [W.hmax,(R.offset m).1])
    rw [show flag V b = 0 by simp [flag,p],Nat.cast_zero,add_zero]
    have cap := W.early p
    unfold mid at cap
    split at cap
    · exact (R.g_ceiling W.window low b gv).mono (add_le_add_right cap _)
    next s =>
      rcases le_total 0 β with pos|neg
      · rw [max_eq_right pos] at cap
        exact (R.g_ceiling W.window low b gv).mono (add_le_add_right cap _)
      rw [max_eq_left neg,add_zero] at cap
      apply R.short_G m gv g win (x v) _ (lt_of_not_ge s)
      intro p
      linarith only [cap,W.window.ceil v gv p]
  exact (R.g_ceiling W.window low u gv).mono (R.other_bill T W g e).1


theorem regular_safe (u v : ι) : Safe P u (BidFirst.bill P u (Y u)) (Y v) := by
  have low := R.regular_floor T win W u
  by_cases g : v ∈ P.G
  · exact R.regular_G T win W u g
  conv => arg 4; rw [plan,if_neg g]
  by_cases c : v ∈ Z
  · rw [if_pos c]
    exact (R.f_title_safe m u _ (Nat.add_le_add_left (flag_le _ _) _)).mono low.1
  rw [if_neg c]
  by_cases k : v = b
  · subst v
    rw [if_pos rfl]
    have cap : d ≤ ⌈h⌉₊+m+flag V b := by have := R.cap; omega
    have high :
        (if u ∈ P.G then (M0 h m : ℝ)+β else start h m + 1) + (flag V b : ℝ) - 1 + σ u ≤
          BidFirst.bill P u (Y u) := by
      by_cases p : b ∈ V
      · rw [show flag V b = 1 by simp [flag,p],Nat.cast_one,add_sub_cancel_right]
        exact low.2.2 p
      rw [show flag V b = 0 by simp [flag,p],Nat.cast_zero,add_zero]
      split
      · linarith only [(R.offset m).2,low.1]
      linarith only [low.1]
    have sub := Nat.cast_sub (R := ℝ) cap
    simp only [Nat.cast_add,M0,start] at high sub
    by_cases hG : u ∈ P.G
    · rw [if_pos hG] at high
      apply ab_safe
      · intro _
        linarith only [high,sub,R.cover u hG,R.matchH]
      linarith only [high,sub,R.cover u hG,R.matchH,rhoG hG]
    rw [if_neg hG] at high
    apply ab_safe
    · intro _
      linarith only [high,sub,R.prev hG,rhoF hG]
    linarith only [high,sub,R.prev hG]
  rw [if_neg k]
  apply a_safe
  change ((M0 h m + flag V v : ℕ) : ℝ) ≤ _
  by_cases p : v ∈ V
  · rw [show flag V v = 1 by simp [flag,p],Nat.cast_add,Nat.cast_one]
    exact add_le_add_right (low.2.1 ⟨v,p⟩) _
  rw [show flag V v = 0 by simp [flag,p],add_zero]
  linarith only [low.1,R.nn u,(R.gap m).2]

end Rise
end EFX.Board.Minimal

