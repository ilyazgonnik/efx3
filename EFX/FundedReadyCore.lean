import EFX.FundedReadyData
import EFX.FundedReadyBound
import EFX.TransferCount

noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w z m k l s n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {L : Frame P q t h X i j r a l w b m}
variable {T U V : Finset ι}

namespace Launch
variable (H : Launch L d z s U)
include H

theorem capZ : z+3 ≤ w := by
  have := H.large
  have := L.S.more
  have := P.copies
  omega

theorem capacity : z+s+P.s 2 < w-U.card := by
  have pos : 0 < ⌈h-((q:ℝ)-a)⌉₊ := Nat.ceil_pos.mpr (by linarith only [H.high])
  have := Nat.le_mul_of_pos_right U.card pos
  have := H.save
  have := H.large
  omega

theorem positive : 0 < H.D.fuel := by
  change 0 < w-U.card-z-s
  have := H.capacity
  omega

theorem space (time : k*P.G.card < H.D.fuel) (g : v ∈ P.G) (n : X v ≠ none) :
    z+m+k+2 ≤ w := by
  have ge : 2 ≤ P.G.card := by
    have ne : i ≠ v := fun e => n (e ▸ L.toEvent.winner)
    have sub : ({i,v}:Finset ι) ⊆ P.G := Finset.insert_subset L.toEvent.inside
      (Finset.singleton_subset_iff.mpr g)
    simpa [ne] using Finset.card_le_card sub
  change k*P.G.card < w-U.card-z-s at time
  have twice := Nat.mul_le_mul_left k ge
  have inc := H.large
  have old := H.save
  have wide : U.card*⌈h-((q:ℝ)-a)⌉₊+2 ≤ P.s 2 ∨ U = ∅ := by
    by_cases ne : U.Nonempty
    · have mem : i ∈ P.G ∩ owners X :=
        Finset.mem_inter.mpr ⟨L.toEvent.inside,(mem_owners _ _).mpr L.toEvent.winner⟩
      have total := Finset.card_sdiff_add_card_inter (owners X) P.G
      rw [Finset.sdiff_eq_inter_compl,Finset.inter_comm (owners X) P.Gᶜ,
        Finset.inter_comm (owners X) P.G,(c_count X).symm.trans L.toEvent.copies] at total
      have := Finset.card_pos.mpr ⟨i,mem⟩
      have := H.spare ne
      left
      omega
    exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp ne)
  rcases wide with enough|eq
  · omega
  rw [eq,Finset.card_empty,zero_mul] at old
  have := P.copies
  omega

theorem step (k : ℕ) (v : ι) :
    H.D.base (k+1) v = H.D.base k v + single 1 := by
  by_cases c : X v = none
  · simp [D,scheme,post,c,cb_step]
  simp [D,scheme,post,c,ab_step,add_assoc]

theorem proper : Proper P H.D := by
  intro k v g
  by_cases c : X v = none
  · left; simp [D,scheme,post,c]
  right
  simp only [D,scheme,post,if_neg c,ab,BidFirst.labels.snd]
  have := (b_bounds g c q).1
  have := L.toEvent.book.depth
  omega

theorem promoted (p : v ∈ U) :
    v ∈ P.G ∧ X v = some false ∧ h-((q:ℝ)-a) < P.rho v :=
  Upgrade.winner H.sub p

theorem stock :
    (∑ v ∈ P.G, H.D.base 0 v 0) + U.card*⌈h-((q:ℝ)-a)⌉₊ = (∑ v, height P q t h X a v) ∧
    (∑ v ∈ P.G, H.D.base 0 v 1) = Jump.B P.G q X + U.card ∧
    (∑ v ∈ P.G, H.D.base 0 v 2) = (P.G ∩ owners X).card := by
  let x (v : ι) (p : Good) := if v ∈ P.G then H.D.base 0 v p else 0
  have eq (v : ι) :
      x v 0 + flag U v * ⌈h-((q:ℝ)-a)⌉₊ = height P q t h X a v ∧
      x v 1 = bcount P q X v + flag U v ∧ x v 2 = flag (P.G ∩ owners X) v := by
    by_cases p : v ∈ U
    · obtain ⟨g,lo,_⟩ := H.promoted p
      simp [x,D,scheme,post,p,g,lo,ab,BidFirst.labels.fst,BidFirst.labels.snd,
        BidFirst.labels.thd,flag,CrossG.height_low g lo]
    by_cases g : v ∈ P.G
    · by_cases c : X v = none
      · simp [x,D,scheme,post,p,g,c,cb,BidFirst.labels.fst,BidFirst.labels.snd,
          BidFirst.labels.thd,flag,height,bcount,Jump.b]
      simp [x,D,scheme,post,p,g,c,ab,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,flag]
    simp [x,g,p,height,flag,bcount,Jump.b]
  have sum (p : Good) : (∑ v,x v p) = (∑ v ∈ P.G,H.D.base 0 v p) := by
    simp [x,← Finset.sum_filter]
  have sa := Finset.sum_congr (rfl : Finset.univ (α:=ι) = Finset.univ) (fun v _ => (eq v).1)
  have sb := Finset.sum_congr (rfl : Finset.univ (α:=ι) = Finset.univ) (fun v _ => (eq v).2.1)
  have sc := Finset.sum_congr (rfl : Finset.univ (α:=ι) = Finset.univ) (fun v _ => (eq v).2.2)
  simp only [Finset.sum_add_distrib,sum,← Finset.sum_mul,sum_flag] at sa sb sc
  exact ⟨sa,sb,sc⟩

end Launch
end EFX.Board.Selection.Last
