import EFX.IntegerCrossPath

/-! In the undiscounted application the endpoint at r−1 is weak.
A flat step permits a further bonus on a C recipient. -/
noncomputable section
namespace EFX.IntegerCross
variable {ι : Type} [DecidableEq ι]
variable {G L C W V : Finset ι} {R : ι → ℝ} {v β : ℝ}
variable {D : ℕ → ℕ} {n b m : ℕ}

namespace Data

theorem extra (H : Data G L C R v) (S : Stage G L C R v W V b β)
    (single : W.card = 1) :
    ∃ W', Stage G L C R v W' V b β ∧ W'.card = 2 ∧ W' ∩ L = W ∩ L := by
  obtain ⟨c,hc⟩ := H.someC
  obtain ⟨j,hj⟩ := H.someLow
  have jl := (Finset.mem_filter.mp hj).1
  have cl : c ∉ L := fun l => Finset.disjoint_left.mp H.dis l hc
  have opp : c ∉ W := by
    intro cw
    have e := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr cw) (by simp [single])
    have eq := S.start hj
    rw [← e,Finset.mem_singleton] at eq
    exact cl (eq ▸ jl)
  have inc : W ⊆ insert c W := Finset.subset_insert _ _
  have eq : insert c W ∩ L = W ∩ L := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_insert]
    constructor
    · rintro ⟨rfl|w,l⟩
      · exact (cl l).elim
      exact ⟨w,l⟩
    · exact fun h => ⟨Or.inr h.1,h.2⟩
  refine ⟨insert c W,?_,by rw [Finset.card_insert_of_notMem opp,single],eq⟩
  refine ⟨Finset.insert_subset (H.subC hc) S.sub,fun _ h => inc (S.start h),
    by rw [eq]; exact S.raised,S.one,S.price,S.band,S.tight,S.tie,
    fun i il iw => S.low i il (fun h => iw (inc h)),?_,?_,
    fun p i ig iw => S.all p i ig (fun h => iw (inc h))⟩
  · intro i iw il
    rcases Finset.mem_insert.mp iw with rfl|w
    · exact (cl il).elim
    · exact S.takes i w il
  · intro i iw il ic j jc jw
    rcases Finset.mem_insert.mp iw with rfl|w
    · exact (ic hc).elim
    · exact S.upper i w il ic j jc (fun h => jw (inc h))

theorem ready (H : Data G L C R v) (lip : ∀ x y, x ≤ y → D y + x ≤ D x + y)
    (mon : ∀ x y, x ≤ y → D x ≤ D y)
    (left : m ≤ (active L R v).card * ⌈v⌉₊ + D (n - (active L R v).card))
    (right : L.card + D (n-G.card) ≤ m) :
    ∃ W V b β, Stage G L C R v W V b β ∧ tally L v D n W b = m + V.card ∧
      (2 ≤ W.card ∨ D (n-W.card-1) < D (n-W.card)) := by
  obtain ⟨W,V,b,β,S,c⟩ := H.crossing lip left right
  by_cases ok : 2 ≤ W.card ∨ D (n-W.card-1) < D (n-W.card)
  · exact ⟨W,V,b,β,S,c,ok⟩
  rw [not_or,not_lt] at ok
  have pos := Finset.card_pos.mpr (H.someLow.mono S.start)
  have one : W.card = 1 := by omega
  have eq : D (n-W.card-1) = D (n-W.card) := le_antisymm (mon _ _ (by omega)) ok.2
  obtain ⟨U,stage,two,inter⟩ := H.extra S one
  refine ⟨U,V,b,β,stage,?_,Or.inl two.ge⟩
  rw [tally,inter,show n-U.card = n-W.card-1 by omega,eq]
  exact c

end Data
end EFX.IntegerCross
