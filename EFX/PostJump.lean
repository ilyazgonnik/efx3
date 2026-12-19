import EFX.Book

/-! Sparse completion on the far side of a jump. Transfer C to the
indifferent F bidder, which creates one more ordinary G position. -/
noncomputable section
namespace EFX.Board
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

theorem Event.post (E : P.Event q t h X i j r)
    (a : P.s 0 ≤ (q+1)*((P.Gᶜ \ owners X).card-1)) : Solvable P.v P.s := by
  let Z := owners X
  let T := insert j (Z.erase i)
  have ig := E.inside
  have jf := E.outside
  have iz : i ∈ Z := by simp [Z,E.winner]
  have jz : j ∉ Z := by simp [Z,E.ordinary]
  have ji : j ≠ i := by intro eq; exact jz (eq.symm ▸ iz)
  have jn : j ∉ Z.erase i := by simp [jz]
  have zpos := Finset.card_pos.mpr (show Z.Nonempty from ⟨i,iz⟩)
  have cnt : T.card = P.s 2 := by
    have eq : Z.card = P.s 2 := (c_count X).symm.trans E.copies
    unfold T
    rw [Finset.card_insert_of_notMem jn,Finset.card_erase_of_mem iz]
    omega
  have win (b : ι) (inT : b ∈ T) : (q : ℝ)*big P.v 0 1 b ≤ P.v b 2 := by
    rcases Finset.mem_insert.mp inT with e|e
    · subst b
      rw [big,max_eq_left (P.other j jf),← P.Kc j,E.tie]
      exact mul_le_mul_of_nonneg_right E.book.hit.hq (P.pos j 0).le
    exact E.book.hit.winners _ (Finset.mem_erase.mp e).2
  refine sparse_groups E.book.hit.n P.pos P.group P.other cnt (cnt.trans_lt P.small) win ?_ ?_
  · have eq : P.Gᶜ \ T = (P.Gᶜ \ Z).erase j := by
      ext l
      by_cases e : l = i
      · subst l; simp [ig]
      by_cases f : l = j
      · subst l; simp [T]
      simp [T,e,f]
    have mem : j ∈ P.Gᶜ \ Z := by simp [jf,jz]
    rw [eq,Finset.card_erase_of_mem mem]
    exact a
  · have eq : P.G \ T = insert i (P.G \ Z) := by
      ext l
      by_cases e : l = i
      · subst l; simp [T,ig,ji.symm]
      by_cases f : l = j
      · subst l; simp [jf,ji]
      simp [T,e,f]
    have ne : i ∉ P.G \ Z := by simp [iz]
    rw [eq,Finset.card_insert_of_notMem ne,Nat.mul_succ,Nat.succ_mul]
    have u := Finset.card_le_card E.book.hit.extra
    have b := E.stock
    have r' := E.bound
    dsimp [Z] at *
    omega

end EFX.Board
