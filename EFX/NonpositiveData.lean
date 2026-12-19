import EFX.PromoteSlots
import EFX.FundedSeed

/-! Simultaneous promotions when the remaining deficit in A is nonpositive.
Holders of C in G receive B first. The other B copies and the extra A can
occupy either a bare upper role or a C position in F. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l z x : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v : ι}
variable {A B : Finset ι}

namespace Nonpositive

def positions (P : Board ι) (q : ℕ) (h : ℝ) (X : ι → Jump.Pick) (a : ℝ) :=
  (P.Gᶜ ∩ owners X) ∪ (uppers X ∪ promote P q h X a)

def seed (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (u : ι) : Bundle :=
  if X u = none then cb (flag P.G u)
  else if u ∈ promote P q h X a then ab 0 (q+1)
  else if u ∈ P.G then ab (height P q t h X a u) (bcount P q X u)
  else ab ⌈h⌉₊ 0

def pad (Y : Allocation ι) (A B : Finset ι) (u : ι) :=
  Y u + triple 0 1 2 (flag A u) (flag B u) 0

theorem position_size (M : Mode P q t h X i j r a) :
    (positions P q h X a).card + (P.G ∩ owners X).card =
      P.s 2 + (uppers X).card + (promote P q h X a).card := by
  have disj : Disjoint (uppers X) (promote P q h X a) := by
    apply Finset.disjoint_left.mpr
    intro u upper pos
    have old := (Finset.mem_filter.mp (promote_sub _ _ _ _ _ pos)).2
    rw [(mem_uppers X u).mp upper] at old; contradiction
  have disj' : Disjoint (P.Gᶜ ∩ owners X) (uppers X ∪ promote P q h X a) := by
    apply Finset.disjoint_left.mpr
    intro u own inner
    have title := (mem_owners X u).mp (Finset.mem_inter.mp own).2
    rcases Finset.mem_union.mp inner with hi|hi
    · rw [(mem_uppers X u).mp hi] at title; contradiction
    rw [(Finset.mem_filter.mp (promote_sub _ _ _ _ _ hi)).2] at title
    contradiction
  have rest : (P.Gᶜ ∩ owners X) = (owners X \ P.G) := by
    ext v; simp [and_comm]
  have s := Finset.card_sdiff_add_card_inter (owners X) P.G
  rw [Finset.inter_comm,← c_count,M.copies] at s
  rw [positions,Finset.card_union_of_disjoint disj',Finset.card_union_of_disjoint disj,rest]
  omega

theorem choose (M : Mode P q t h X i j r a) (small : (P.G ∩ owners X).card ≤ z)
    (cap : z+x ≤ P.s 2+(uppers X).card+(promote P q h X a).card) :
    ∃ A B : Finset ι, A ⊆ positions P q h X a ∧ B ⊆ positions P q h X a ∧ Disjoint A B ∧
       A.card = x ∧ B.card + (P.G ∩ owners X).card = z := by
  have e := position_size M
  obtain ⟨A,sub,k⟩ := Finset.exists_subset_card_eq
    (show x ≤ (positions P q h X a).card by omega)
  obtain ⟨B,sb,y⟩ := Finset.exists_subset_card_eq
    (show z-(P.G ∩ owners X).card ≤ (positions P q h X a \ A).card by
      rw [Finset.card_sdiff_of_subset sub]; omega)
  exact ⟨A,B,sub,sb.trans Finset.sdiff_subset,
    Finset.disjoint_left.mpr (fun _ a b => (Finset.mem_sdiff.mp (sb b)).2 a),k,by omega⟩

theorem flow (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (u : ι) :
    seed P q t h X a u 0 + flag (promote P q h X a) u * ⌈h-((q:ℝ)-a)⌉₊ =
      flag (P.Gᶜ \ owners X) u * ⌈h⌉₊ + height P q t h X a u ∧
    seed P q t h X a u 1 = bcount P q X u + flag (P.G ∩ owners X) u +
      flag (promote P q h X a) u ∧
    seed P q t h X a u 2 = flag (owners X) u := by
  by_cases e : u ∈ promote P q h X a
  · obtain ⟨g,low⟩ := Finset.mem_filter.mp (promote_sub _ _ _ _ _ e)
    simp [seed,e,g,low,flag,ab,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,height,rate,bcount,Jump.b]
  by_cases c : X u = none
  · simp [seed,c,e,flag,cb,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,height,bcount,Jump.b]
  by_cases g : u ∈ P.G
  · simp [seed,e,c,g,flag,ab,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd]
  simp [seed,e,c,g,flag,ab,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,height,bcount,Jump.b]

theorem stocks (M : Mode P q t h X i j r a) (A B : Finset ι) :
    supply (pad (seed P q t h X a) A B) 0 + (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ =
      BidFirst.cost P q t h X a + A.card ∧
    supply (pad (seed P q t h X a) A B) 1 =
      Jump.B P.G q X + (P.G ∩ owners X).card + (promote P q h X a).card + B.card ∧
    supply (pad (seed P q t h X a) A B) 2 = P.s 2 := by
  have data := flow P q t h X a
  simp only [supply,pad,Pi.add_apply,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,
    Finset.sum_add_distrib,sum_flag,add_zero]
  refine ⟨?_,?_,?_⟩
  · have sum := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ)
      (fun u _ => (data u).1)
    simp only [Finset.sum_add_distrib,← Finset.sum_mul,sum_flag] at sum
    unfold BidFirst.cost
    omega
  · simp only [(fun u => (data u).2.1),Finset.sum_add_distrib,sum_flag]
    rfl
  simp only [(fun u => (data u).2.2),sum_flag,← c_count,M.copies]

end Nonpositive
end EFX.Board.Selection
