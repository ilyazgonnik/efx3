import EFX.IntegerCrossG

noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense IntegerCross
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j u x : ι}
variable {W V : Finset ι}

namespace CrossF

variable {z n k l y s : ℕ} {d : ι} {Y : Allocation ι} {Z : Finset ι}

def title := triple 0 1 2 1 0 1
def beginAt (P : Board ι) (Y : Allocation ι) (Z : Finset ι) (d : ι) (h : ℝ)
    (n y : ℕ) (u : ι) :=
  if u ∈ P.G then Y u else if u ∈ Z then title else
  if u = d then ab (⌈h⌉₊-n) y else ab ⌈h⌉₊ 0

omit [DecidableEq ι] in
theorem bill_title (P : Board ι) (u : ι) : BidFirst.bill P u title = 1 + P.K u := by
  simp [title,BidFirst.bill,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd]

theorem safe_title (E : P.Event q t h X i j r) (H : Support P q t h X a) (u : ι) :
    Safe P u (h + net P q t h X a u) title := by
  unfold Safe
  rw [bill_title]
  refine ⟨by linarith only [H.title u,P.one_R u],?_⟩
  intro p hp
  rcases BidFirst.labels.cover p with rfl|rfl|rfl
  · simp [row]; linarith only [H.title u]
  · simp [title,BidFirst.labels.snd] at hp
  · simp [row]; linarith only [H.one E u,P.one_R u]

theorem title_count (A : Roster P q t h X a d Z) :
    (P.Gᶜ ∩ Z).card = (P.Gᶜ ∩ owners X).card := by
  have l := Finset.card_sdiff_add_card_inter P.Gᶜ Z
  have h := Finset.card_sdiff_add_card_inter P.Gᶜ (owners X)
  have := A.count
  omega

theorem count_split (u : ι) (f : u ∉ P.G)
    (A : Roster P q t h X a d Z) (cap : n ≤ ⌈h⌉₊) :
    beginAt P Y Z d h n y u 0 + n * flag {d} u =
      flag (P.Gᶜ \ Z) u * ⌈h⌉₊ + flag (P.Gᶜ ∩ Z) u ∧
    beginAt P Y Z d h n y u 1 = y * flag {d} u ∧
    beginAt P Y Z d h n y u 2 = flag (P.Gᶜ ∩ Z) u := by
  by_cases c : u ∈ Z
  · have ud : u ≠ d := fun eq => A.openD (eq ▸ c)
    simp [beginAt,f,c,ud,flag,title,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd]
  by_cases ud : u = d
  · subst u
    simp [beginAt,f,c,ab,flag,Nat.sub_add_cancel cap,
      BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd]
  simp [beginAt,f,c,ud,ab,flag,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd]

theorem stock (G : IntegerCrossG P q t h X a Y s k)
    (A : Roster P q t h X a d Z) (cap : n ≤ ⌈h⌉₊) :
    supply (beginAt P Y Z d h n y) 0 + n + s =
      cost P q t h X a + (P.Gᶜ ∩ owners X).card ∧
    supply (beginAt P Y Z d h n y) 1 = Jump.B P.G q X + k + y ∧
    supply (beginAt P Y Z d h n y) 2 = P.s 2 := by
  let B := beginAt P Y Z d h n y
  have sum (p : Good) : supply B p = (∑ u ∈ P.G, Y u p) + ∑ u ∈ P.Gᶜ, B u p := by
    unfold supply
    rw [← Finset.sum_add_sum_compl P.G]
    congr 1
    exact Finset.sum_congr rfl fun u g => by simp [B,beginAt,g]
  have flagsF (U : Finset ι) (sub : U ⊆ P.Gᶜ) : ∑ u ∈ P.Gᶜ, flag U u = U.card := by
    rw [← sum_flag U]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ ng => if_neg (fun m => ng (sub m)))
  have df : {d} ⊆ P.Gᶜ := Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr A.outside)
  have f := flagsF {d} df
  rw [Finset.card_singleton] at f
  have count (u : ι) (f : u ∈ P.Gᶜ) :=
    count_split (Y:=Y) (y:=y) u (Finset.mem_compl.mp f) A cap
  have comp := flagsF (P.Gᶜ ∩ Z) Finset.inter_subset_left
  rw [title_count A] at comp
  refine ⟨?_,?_,?_⟩
  · have e := Finset.sum_congr (rfl : P.Gᶜ = P.Gᶜ) (fun u g => (count u g).1)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,f,mul_one,Finset.sum_add_distrib,
      ← Finset.sum_mul,flagsF _ Finset.sdiff_subset,A.count,comp] at e
    rw [sum,cost]
    have := G.A
    unfold B
    omega
  · have e := Finset.sum_congr (rfl : P.Gᶜ = P.Gᶜ) (fun u g => (count u g).2.1)
    rw [← Finset.mul_sum,f,mul_one] at e
    rw [sum,G.B]
    exact congrArg _ e
  · have e := Finset.sum_congr (rfl : P.Gᶜ = P.Gᶜ) (fun u g => (count u g).2.2)
    rw [comp] at e
    have u : (P.G ∩ Z) = P.G ∩ owners X := by
      ext x
      by_cases g : x ∈ P.G
      · simp [g,A.G x g]
      simp [g]
    have partition := Finset.sum_add_sum_compl P.G (flag Z)
    have aG : ∑ u ∈ P.G, flag Z u = (P.G ∩ Z).card := by
      simp only [flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      congr 1
    have aF : ∑ u ∈ P.Gᶜ, flag Z u = (P.Gᶜ ∩ Z).card := by
      simp only [flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      congr 1
    rw [aG,aF,u,title_count A,sum_flag,A.quota] at partition
    rw [sum,G.C]
    unfold B
    rw [e,partition]

end CrossF
end EFX.Board.Selection
