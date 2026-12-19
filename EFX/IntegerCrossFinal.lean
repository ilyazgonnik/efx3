import EFX.IntegerCrossSolve
import EFX.IntegerCrossOuter

/-! Completing both sides of the integer crossing and restoring all
reserved layers. The event may be the original or a discounted event. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense IntegerCross
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j u x : ι}
variable {W V : Finset ι}

variable {z n k l y s : ℕ} {d : ι} {Y : Allocation ι} {Z : Finset ι}

namespace CrossF

theorem close_plan (E : P.Event q t h X i j r) (H : Support P q t h X a)
    (G : IntegerCrossG P q t h X a Y s k)
    (T : Plan P q t h X a n z y)
    (pay : P.s 0 + n + s = cost P q t h X a + l*P.Gᶜ.card + (P.Gᶜ ∩ owners X).card)
    (stockB : r = z + k + l*P.G.card) : Solvable P.v P.s := by
  obtain ⟨d,df,win⟩ := E.bidH_attained y
  obtain ⟨Z,A⟩ := roster_exists E a df
  have side (u : ι) (f : u ∈ P.Gᶜ \ Z) : u ∉ P.G :=
    Finset.mem_compl.mp (Finset.mem_sdiff.mp f).1
  obtain ⟨B,eq,fair⟩ := append_all ⟨d,A.pos⟩ side (safe T E G A H win)
    (start_shape A) (outside T E G A H)
  obtain ⟨ctA,ctB,ctC⟩ := stock (y:=y) G A T.room
  refine BidFirst.close (l:=l) ?_ ?_ ?_ fair
  · rw [eq]
    simp [parcel]
    omega
  · rw [eq]
    simp [parcel,ctB,E.book.stock]
    have := T.fit
    omega
  · rw [eq]
    simp [parcel,ctC]

end CrossF

theorem integer_cross (M : Mode P q t h X i j r a) (one : (q:ℝ)+1 ≤ h+a)
    (bare : h ≤ q+t) (step : (promote P q h X a).Nonempty)
    (stockB : r = w+l*P.G.card) (large : P.G.card < w)
    (pay : P.s 0 + m = cost P q t h X a + l*P.Gᶜ.card + (P.Gᶜ ∩ owners X).card)
    (lo : (oldLower P X).card + P.bidD q t h (w-P.G.card) ≤ m)
    (hi : m ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w-(promote P q h X a).card)) :
    Solvable P.v P.s := by
  obtain ⟨Y,s,k,G,pos,cap,budget,adj⟩ :=
    integer_cross_G M.toEvent M.support one bare step lo hi
  obtain ⟨y,T⟩ := CrossF.choose_plan M (show 0 < w-k by omega) (by omega)
    (adj.imp_left (fun _ => by omega))
  exact CrossF.close_plan M.toEvent M.support G T (l:=l) (by omega) (by omega)

theorem Transfer.integer_cross (T : Transfer P q t h X r a l w m)
    (M : Mode P q t h X i j r a)
    (one : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t)
    (step : (promote P q h X a).Nonempty) (excess : (oldLower P X).card ≤ m)
    (hi : m + P.bidD q t h w ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w+P.G.card-(promote P q h X a).card)) : Solvable P.v P.s := by
  exact Selection.integer_cross M one bare step T.stock (by have := T.pos; omega)
    (m:=m + P.bidD q t h w) (by rw [← Nat.add_assoc]; exact T.pay)
    (by rw [Nat.add_sub_cancel]; exact Nat.add_le_add_right excess _) hi

theorem Second.integer_cross (T : Second P q t h X r a l w b m)
    (M : Mode P q t h X i j r a)
    (one : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t)
    (step : (promote P q h X a).Nonempty) (large : P.G.card < w)
    (lo : (oldLower P X).card + P.bidD q t h (w-P.G.card) ≤
      b+1+m+(P.Gᶜ ∩ owners X).card)
    (hi : b+1+m+(P.Gᶜ ∩ owners X).card ≤ (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ +
      P.bidD q t h (w-(promote P q h X a).card)) : Solvable P.v P.s := by
  exact Selection.integer_cross M one bare step T.stock large (by have := T.pay; omega) lo hi

end EFX.Board.Selection
