import EFX.BidFirstRoster
import EFX.BidFirstRestore
import EFX.BidFirstSelect

/-! The first crossing with arbitrary population, ordinary heights, C count
and whole layers restored after crossing. -/
noncomputable section
namespace EFX.Board.BidFirst
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j : ι}

variable {n R z l : ℕ} {d : ι} {Z U V : Finset ι} {w : ℝ}

theorem Selected.safe (m : Selected P q t h X a w d z) (x : ℕ) (u : ι) :
    Safe P u (x + w + net P q t h X a u) (ab x z) := by
  by_cases g : u ∈ P.G
  · apply ab_safe
    · intro _
      linarith only [m.side u g]
    linarith only [m.side u g,rhoG g]
  apply ab_safe
  · intro _
    linarith only [m.prev u g,rhoF g]
  linarith only [m.prev u g]

def target (h : ℝ) (n : ℕ) : ℝ := h + n - ⌈h⌉₊

theorem ceilQ (E : P.Event q t h X i j r) : q ≤ ⌈h⌉₊ := by
  exact_mod_cast E.book.base_le.trans (Nat.le_ceil h)

theorem ceilGap (E : P.Event q t h X i j r) : (⌈h⌉₊ : ℝ) < h+1 :=
  Nat.ceil_lt_add_one (zero_le_one.trans (P.unit.trans E.floor))

theorem targetEq (nle : n ≤ ⌈h⌉₊) :
    ((⌈h⌉₊ - n : ℕ) : ℝ) + target h n = h := by
  rw [target,Nat.cast_sub nle]
  ring

theorem fullOwn (E : P.Event q t h X i j r)
    (T : Roster P q t h X a d Z) (m : Selected P q t h X a (target h n) d z)
    (nle : n ≤ ⌈h⌉₊) (U : Finset ι) (u : ι) :
    h + net P q t h X a u ≤ bill P u (initial P q t h X a d Z U ∅ n z u) := by
  rw [initial]
  by_cases c : u ∈ Z
  · rw [if_pos c,cb_bill,T.entitled u c]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (P.rho_pos u).le)
  rw [if_neg c]
  by_cases g : u ∈ P.G
  · rw [if_pos g,ab_bill]
    exact height_own E a g (fun e => c ((T.G u g).mpr e))
  rw [if_neg g]
  by_cases x : u = d
  · subst u
    rw [if_pos rfl,ab_bill]
    linarith only [m.meets,targetEq nle]
  rw [if_neg x,ab_bill,T.free u g c x]
  simpa [flag] using Nat.le_ceil h

theorem fullTargets (E : P.Event q t h X i j r) (C : Support P q t h X a)
    (T : Roster P q t h X a d Z) (m : Selected P q t h X a (target h n) d z)
    (nle : n ≤ ⌈h⌉₊) (U : Finset ι) (u v : ι) :
    Safe P u (h + net P q t h X a u) (initial P q t h X a d Z U ∅ n z v) := by
  rw [initial]
  by_cases c : v ∈ Z
  · rw [if_pos c]
    exact cb_safe (flag_le _ _) (C.title u) (C.one E u)
  rw [if_neg c]
  by_cases g : v ∈ P.G
  · rw [if_pos g]
    exact ordinary_safe E C u g (fun k => c ((T.G v g).mpr k))
  rw [if_neg g]
  by_cases x : v = d
  · rw [if_pos x]
    have s := m.safe (⌈h⌉₊-n) u
    rwa [targetEq nle] at s
  rw [if_neg x,show flag (∅ : Finset ι) v = 0 by simp [flag],Nat.sub_zero]
  apply a_safe
  linarith only [C.nn u,ceilGap E]

theorem full (E : P.Event q t h X i j r) (C : Support P q t h X a)
    (m : Selected P q t h X a (target h n) d z)
    (zle : z + l*P.G.card ≤ r)
    (stockA : P.s 0 + n = cost P q t h X a + l*P.Gᶜ.card)
    (capacity : r ≤ z + l*P.G.card + P.s 2) :
    Solvable P.v P.s := by
  have nle : n ≤ ⌈h⌉₊ := by
    have zr : z ≤ q := (Nat.le_add_right _ _).trans (zle.trans E.bound)
    have first := m.meets
    unfold target at first
    have zn : (n : ℝ) < (z : ℝ) + 1 := by
      linarith only [first,ceilGap E,C.nn d,mul_le_mul_of_nonneg_left (rhoF m.donor)
        (Nat.cast_nonneg z (α := ℝ))]
    have nz : n < z+1 := by exact_mod_cast zn
    exact (Nat.le_of_lt_succ nz).trans (zr.trans (ceilQ E))
  obtain ⟨Z,T⟩ := roster_exists E a m.donor
  have e : r - (z + l*P.G.card) ≤ Z.card := by rw [T.quota]; omega
  obtain ⟨U,_,sub,card⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) e
  let Y := initial P q t h X a d Z U ∅ n z
  apply close (Y := Y) (l := l)
  · have ac := T.aCount U z nle (E.book.depth.trans (ceilQ E)) (Finset.empty_subset _)
    simp only [Finset.card_empty,add_zero] at ac
    unfold Y
    omega
  · unfold Y
    rw [T.bCount n z ∅ sub,card,E.book.stock]
    omega
  · exact T.cCount _ _ _ _
  · exact fun u v => (fullTargets E C T m nle U u v).mono (fullOwn E T m nle U u)

theorem first (E : P.Event q t h X i j r) (C : Support P q t h X a) (np : 0 < n)
    (Rp : 0 < R) (Rle : R + l*P.G.card ≤ r)
    (stockA : P.s 0 + n = cost P q t h X a + l*P.Gᶜ.card)
    (B : controls P q t h X a R) (hi : reaches P q t h (target h n) R)
    (capacity : ∀ z, 0 < z → reaches P q t h (target h n) z →
        r ≤ z + l*P.G.card + P.s 2) :
    Solvable P.v P.s := by
  have pos : 0 ≤ target h n := by
    unfold target
    linarith only [ceilGap E,show (1 : ℝ) ≤ n by exact_mod_cast np]
  obtain ⟨z,d,zR,m,_⟩ := select B hi pos Rp
  have meet := m.meets
  rw [netF _ _ _ _ _ m.donor] at meet
  exact full E C m (Nat.le_trans (Nat.add_le_add_right zR _) Rle) stockA
    (capacity z m.positive ⟨d,m.donor,meet⟩)

end EFX.Board.BidFirst
