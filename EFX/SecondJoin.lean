import EFX.SecondReceipt
import EFX.SecondRoles

/-! Join the two repaired groups. The active low and designated positions
retain their conditional caps, even when several bonus copies were reclaimed. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

variable {L : Frame P q t h X i j r a l w b m} {A V C : Finset ι} {Y W : Allocation ι}
variable {M c s N k : ℕ} {e : ι}

variable {p : ℕ} {T : Finset ι} {F G : Allocation ι}

def stitch (P : Board ι) (F G : Allocation ι) : Allocation ι :=
  fun v => if v ∈ P.G then G v else F v

theorem split_sum (P : Board ι) (F G : Allocation ι) (x : Good) :
    supply (stitch P F G) x = (∑ k ∈ P.G, G k x) + (∑ k ∈ P.Gᶜ, F k x) := by
  rw [← sumAB P _ x]
  congr 1
  · exact Finset.sum_congr rfl (fun i hi => by rw [stitch,if_pos hi])
  exact Finset.sum_congr rfl (fun i hi => by rw [stitch,if_neg (Finset.mem_compl.mp hi)])

omit [Fintype ι] in
theorem within {f : ι → ℕ} {A : Finset ι} (du : d ∈ A)
    (vu : v ∈ A) (ne : v ≠ d) : f d + f v ≤ ∑ i ∈ A, f i := by
  rw [← Finset.add_sum_erase _ _ du]
  exact Nat.add_le_add_left (Finset.single_le_sum (fun i _ => Nat.zero_le (f i))
    (Finset.mem_erase.mpr ⟨ne,vu⟩)) _

namespace RepairF
variable (H : RepairF L z p Y d A F)
include H

theorem guarded (sel : Selected P q t h X a b e z) (depth : b < z)
    (bound : (∑ k ∈ P.Gᶜ, F k 1) < w)
    (gu : u ∈ P.G) (fv : v ∉ P.G) :
    Safe P u (h + net P q t h X a u) (F v) := by
  have off : u ∉ A := fun h => Finset.mem_compl.mp (H.side h) gu
  obtain ⟨y,yz,dy⟩ := H.donor
  have yd : F d 1 = y := by simp [dy,ab,labels.snd]
  by_cases va : v ∈ A
  · rw [← show guardFloor L A u = h + net P q t h X a u by simp [guardFloor,gu]]
    by_cases vd : v = d
    · subst v; rw [dy]
      have up : F d 1 ≤ ∑ i ∈ P.Gᶜ, F i 1 := Finset.single_le_sum
        (fun i _ => Nat.zero_le (F i 1)) (H.side H.active)
      exact donor_cap L off (by omega)
    obtain ⟨x,_,eq⟩ := H.low _ va vd
    rw [eq]
    have up := within (f := fun i => F i 1) (H.side H.active) (H.side va) vd
    simp only [yd,eq,ab,labels.snd] at up
    exact normal_cap L sel depth off (by omega)
  rcases H.fixed _ fv va with eq|eq
  · rw [eq]
    apply a_safe
    rw [Nat.cast_succ]
    linarith only [L.floor,L.net_nn u]
  rw [eq]
  have one := L.first_support.one L.toEvent u
  have c := L.first_support.title u
  simp [Safe,bill,cb,labels.fst,labels.snd,labels.thd,single]
  refine ⟨by linarith only [c,P.one_R u],?_⟩
  intro x pos
  rcases labels.cover x with rfl|rfl|rfl
  · simp [row]; linarith only [c]
  · simp [labels.snd] at pos
  simp [row]; linarith only [one,P.one_R u]

theorem route (J : RepairG L T G) (sel : Selected P q t h X a b e z) (depth : b < z)
    (bound : (∑ k ∈ P.Gᶜ, F k 1) < w) :
    Route L A z (A.erase d).card 0 ((∑ k ∈ P.Gᶜ, F k 1) - z) (stitch P F G) := by
  have off (x : ι) (h : x ∈ A) := Finset.mem_compl.mp (H.side h)
  refine ⟨off,?_,?_,d,A.erase d,∅,?_,rfl,rfl⟩
  · intro u
    by_cases g : u ∈ P.G
    · rw [stitch,if_pos g,guardFloor,if_pos g]; exact J.own _ g
    rw [stitch,if_neg g,guardFloor,if_neg g]
    split
    · exact (le_max_left _ _).trans (H.paid _ g)
    next f => exact H.frozen _ g f
  · intro u v
    by_cases gu : u ∈ P.G
    · rw [stitch,if_pos gu]
      by_cases gv : v ∈ P.G
      · rw [stitch,if_pos gv]; exact Or.inl (J.safe _ gu _ gv)
      rw [stitch,if_neg gv]
      exact Or.inl ((H.guarded sel depth bound gu gv).mono (J.own _ gu))
    rw [stitch,if_neg gu]
    by_cases gv : v ∈ P.G
    · rw [stitch,if_pos gv]
      exact (J.outer _ gu _ gv).mono (H.paid _ gu)
    rw [stitch,if_neg gv]
    exact Or.inl (H.safe _ gu _ gv)
  refine ⟨H.active,Finset.erase_subset _ _,Finset.empty_subset _,by simp,by simp,by simp,?_,?_,?_,by simp⟩
  · intro v a
    by_cases e : v = d
    · exact Or.inl e
    exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨e,a⟩))
  · obtain ⟨y,yz,dy⟩ := H.donor
    have up : F d 1 ≤ ∑ i ∈ P.Gᶜ, F i 1 := Finset.single_le_sum
      (fun i _ => Nat.zero_le (F i 1)) (H.side H.active)
    rw [dy,ab,labels.snd] at up
    exact ⟨y,yz,by omega,by rw [stitch,if_neg (off _ H.active),dy]⟩
  intro v m
  obtain ⟨ne,va⟩ := Finset.mem_erase.mp m
  obtain ⟨x,xp,eq⟩ := H.low _ va ne
  obtain ⟨y,yz,dy⟩ := H.donor
  have up := within (f := fun i => F i 1) (H.side H.active) (H.side va) ne
  simp only [dy,eq,ab,labels.snd] at up
  exact ⟨x,xp,by omega,by rw [stitch,if_neg (off _ va),eq]⟩

end RepairF
end EFX.Board.BidFirst.Shifted
