import EFX.IntegerCrossAdjust

/-! Stopping at a partial G layer. The artificial value after the
budget is exhausted excludes any witness using too many bonuses. -/
noncomputable section
namespace EFX.IntegerCross
variable {ι : Type} [DecidableEq ι]
variable {G L C W V : Finset ι} {R : ι → ℝ} {v β : ℝ}
variable {D : ℕ → ℕ} {n b m : ℕ}

def clip (D : ℕ → ℕ) (g m : ℕ) (z : ℕ) := if g ≤ z then D (z-g) else m+1
variable {g : ℕ}

theorem clip_lip (zero : D 0 = 0) (lip : ∀ x y, x ≤ y → D y + x ≤ D x + y)
    (x y : ℕ) (le : x ≤ y) : clip D g m y + x ≤ clip D g m x + y := by
  unfold clip
  have := lip (x-g) (y-g) (by omega)
  have := lip 0 (y-g) (Nat.zero_le _)
  split <;> split <;> omega

theorem unclip (S : Stage G L C R v W V b β)
    (c : tally L v (clip D G.card m) (n+G.card) W b = m + V.card) :
    W.card ≤ n ∧ tally L v D n W b = m + V.card := by
  have low : V.card ≤ (W ∩ L).card * (⌈v⌉₊ - b) := by
    by_cases u : V.Nonempty
    · have l : b < ⌈v⌉₊ := Nat.lt_ceil.mpr (by linarith only [S.tie u,S.one])
      exact (Finset.card_le_card S.raised).trans (Nat.le_mul_of_pos_right _ (by omega))
    · rw [Finset.not_nonempty_iff_eq_empty.mp u,Finset.card_empty]
      exact Nat.zero_le _
  have cap := Finset.card_le_card S.sub
  rw [tally,clip] at c
  split at c
  · constructor
    · omega
    · rw [show n+G.card-W.card-G.card = n-W.card by omega] at c
      exact c
  · omega

namespace Data

theorem stop_price (H : Data G L C R v) (lip : ∀ x y, x ≤ y → D y + x ≤ D x + y)
    (fail : ¬ Hit G L C R v D n m)
    (ge : m < tally L v D n (active G R v) 0)
    (pay : Paid G R W β) (lo : 1 ≤ β) (hi : β ≤ v) :
    m < tally L v D n W ⌈v-β⌉₊ := by
  generalize be : ⌈v-β⌉₊ = b
  have low : v-β ≤ (b:ℝ) := by rw [← be]; exact Nat.le_ceil _
  cases b with
  | zero =>
    have sub : active G R v ⊆ W := by
      intro i ig
      obtain ⟨g,r⟩ := Finset.mem_filter.mp ig
      exact Classical.byContradiction (fun iw => r.not_ge ((pay.leaves i g iw).trans hi))
    exact H.expand lip fail lo le_rfl hi low (by simp) (active_paid G R v) pay sub ge
  | succ b =>
    have gt : (b:ℝ) < v-β := Nat.lt_ceil.mp (by omega)
    have le : b < ⌈v⌉₊ := Nat.lt_ceil.mpr (by linarith only [gt,lo])
    have one : 1 ≤ v-b := by linarith only [gt,lo]
    have ub : v-b ≤ v := sub_le_self _ (Nat.cast_nonneg _)
    have p := H.passage lip fail ge le
    rw [max_eq_right one] at p
    have ok := H.raise_step fail one (by ring) le (active_paid G R _) p
    refine H.expand lip fail lo ub (by linarith only [gt]) low (by push_cast; linarith)
      (active_paid G R _) pay ?_ ok
    intro i ig
    obtain ⟨g,r⟩ := Finset.mem_filter.mp ig
    exact Classical.byContradiction fun iw => by linarith only [r,pay.leaves i g iw,gt]

theorem limited (H : Data G L C R v) (zero : D 0 = 0)
    (lip : ∀ x y, x ≤ y → D y + x ≤ D x + y)
    (left : m ≤ (active L R v).card * ⌈v⌉₊ + D (n - (active L R v).card))
    (pay : Paid G R W β) (cw : W.card = n) (lo : 1 ≤ β) (hi : β ≤ v)
    (right : (W ∩ L).card * (⌈v⌉₊ - ⌈v-β⌉₊) ≤ m) :
    ∃ U V b p, Stage G L C R v U V b p ∧ U.card ≤ n ∧ tally L v D n U b = m + V.card := by
  have sub : active L R v ⊆ W := by
    intro i ig
    obtain ⟨g,r⟩ := Finset.mem_filter.mp ig
    exact Classical.byContradiction (fun iw => r.not_ge ((pay.leaves i (H.sub g) iw).trans hi))
  have lt : (active L R v).card ≤ n := (Finset.card_le_card sub).trans cw.le
  have ask : Hit G L C R v (clip D G.card m) (n+G.card) m := by
    by_contra fail
    have lip' := clip_lip (g:=G.card) (m:=m) zero lip
    have ge := H.initial lip' fail (by
      rw [clip,if_pos (by omega),show n + G.card - (active L R v).card - G.card =
        n - (active L R v).card by omega]
      exact left)
    have test := H.stop_price lip' fail ge pay lo hi
    rw [tally,clip,cw,if_pos (by omega),show n + G.card - n - G.card = 0 by omega,zero,
      add_zero] at test
    exact (not_lt.mpr right) test
  obtain ⟨U,V,b,p,S,c⟩ := ask
  exact ⟨U,V,b,p,S,unclip S c⟩

end Data
end EFX.IntegerCross
