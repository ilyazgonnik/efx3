import EFX.SecondStopData

/-! Stocks and frozen positions that stay unchanged during the first pass. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

variable {L : Frame P q t h X i j r a l w b m} {A V C : Finset ι} {Y W : Allocation ι}
variable {M c s N k : ℕ} {e : ι}

def kept (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (v : ι) :=
  if X v = none then cb 0 else ab (height P q t h X a v) (bcount P q X v)

structure Receipt (_L : Frame P q t h X i j r a l w b m) (A : Finset ι)
    (z n : ℕ) (Y : Allocation ι) : Prop where
  fixedG : ∀ u ∈ P.G, Y u = kept P q t h X a u
  fixedF : ∀ u ∉ P.G, u ∉ A → Y u = ab (⌊h⌋₊+1) 0 ∧ net P q t h X a u = 0
  Acount : supply Y 0 + l*P.Gᶜ.card = P.s 0
  Bcount : supply Y 1 = Jump.B P.G q X + z + m + n
  Ccount : supply Y 2 = P.s 2

theorem sumAB (P : Board ι) (Y : Allocation ι) (x : Good) :
    (∑ k ∈ P.G, Y k x) + (∑ k ∈ P.Gᶜ, Y k x) = supply Y x :=
  Finset.sum_add_sum_compl _ _

theorem splitC (E : P.Event q t h X i j r) :
    (P.G ∩ owners X).card + (P.Gᶜ ∩ owners X).card = P.s 2 := by
  rw [Finset.inter_comm,Finset.inter_comm P.Gᶜ]
  have eq : owners X ∩ P.Gᶜ = owners X \ P.G := by ext; simp
  rw [eq,add_comm,Finset.card_sdiff_add_card_inter,← c_count,E.copies]

namespace Receipt
variable (R : Receipt L A z n Y)
include R

theorem move (side : ∀ u ∈ A, u ∉ P.G) (off : ∀ u ∉ A, W u = Y u)
    (stock : supply W = supply Y + parcel k 1) :
    Receipt L A z (n+k) W := by
  refine ⟨fun u g => (off u (fun h => side u h g)).trans (R.fixedG _ g),?_,?_,?_,?_⟩
  · intro u f na; rw [off u na]; exact R.fixedF u f na
  · simpa [stock,parcel] using R.Acount
  · simp [stock,parcel,R.Bcount,add_assoc]
  · simp [stock,parcel,R.Ccount]

theorem usedA : (∑ k ∈ P.Gᶜ, Y k 0) + (∑ k, height P q t h X a k) + l*P.Gᶜ.card = P.s 0 := by
  have co : (∑ k ∈ P.G, Y k 0) = ∑ k, height P q t h X a k := by
    refine (Finset.sum_congr rfl (g := fun u => height P q t h X a u) ?_).trans ?_
    · intro u g; rw [R.fixedG _ g,kept]; split
      next e => simp [cb,labels.fst,height,e]
      simp [ab,labels.fst]
    exact Finset.sum_subset (Finset.subset_univ _) (by intro u _ f; simp [height,f])
  rw [← co,add_comm _ (∑ k ∈ P.G, Y k 0),sumAB]
  exact R.Acount

theorem usedB : ∑ k ∈ P.Gᶜ, Y k 1 = z+m+n := by
  have co : (∑ k ∈ P.G, Y k 1) = Jump.B P.G q X := by
    refine (Finset.sum_congr rfl (g := fun u => bcount P q X u) ?_).trans ?_
    · intro u g; rw [R.fixedG _ g,kept]; split
      next e => simp [cb,labels.snd,bcount,Jump.b,e]
      simp [ab,labels.snd]
    exact Finset.sum_subset (Finset.subset_univ _) (by intro u _ f; simp [bcount,Jump.b,f])
  have s := sumAB P Y 1
  rw [co,R.Bcount] at s
  omega

end Receipt
end EFX.Board.BidFirst.Shifted
