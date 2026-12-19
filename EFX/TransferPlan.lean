import EFX.TransferData
import EFX.TopSet

noncomputable section
namespace EFX.Board.Selection
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r m : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v : ι}

open Dense
/-- Give everyone in G a B. Those in U give up an A. -/
def dropA (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (U : Finset ι) (u : ι) := height P q t h X a u - flag U u

def transfer (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (U : Finset ι) (u : ι) : Bundle :=
  if X u = none then cb 1 else ab (dropA P q t h X a U u) (bcount P q X u + 1)

structure Released (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (U : Finset ι) : Prop where
  top : Quota.Top (positiveG P q t h X a)
    (fun j => (height P q t h X a j : ℝ) + rate q t X a j) U

namespace Released
variable {U : Finset ι} (T : Released P q t h X a U)
include T

theorem sub (mem : u ∈ U) : u ∈ P.G ∧ 0 < height P q t h X a u :=
  Finset.mem_filter.mp (T.top.sub mem)

theorem less (u : ι) : flag U u ≤ height P q t h X a u := by
  by_cases m : u ∈ U
  · rw [flag,if_pos m]; exact (T.sub m).2
  simp [flag,m]

theorem count (u : ι) : dropA P q t h X a U u + flag U u = height P q t h X a u :=
  Nat.sub_add_cancel (T.less u)

theorem countR (u : ι) : (dropA P q t h X a U u : ℝ) + (flag U u : ℝ)
    = (height P q t h X a u : ℝ) := by exact_mod_cast T.count u

theorem ordinary (mem : u ∈ U) : X u ≠ none := by
  intro c
  have hh := (T.sub mem).2
  simp [height,c] at hh

theorem counts (u : ι) :
    transfer P q t h X a U u 0 + flag U u = height P q t h X a u ∧
    transfer P q t h X a U u 1 = bcount P q X u + 1 ∧
    transfer P q t h X a U u 2 = flag (owners X) u := by
  by_cases c : X u = none
  · have out : u ∉ U := fun e => T.ordinary e c
    simp [transfer,c,flag,height,bcount,Jump.b,out,cb,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd]
  · simp only [transfer,if_neg c,ab,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,T.count]
    simp [flag,c]

theorem stocks :
    (∑ i ∈ P.G, transfer P q t h X a U i 0) + U.card = ∑ i, height P q t h X a i ∧
    (∑ i ∈ P.G, transfer P q t h X a U i 1) = Jump.B P.G q X + P.G.card ∧
    (∑ i ∈ P.G, transfer P q t h X a U i 2) = (P.G ∩ owners X).card := by
  have subU : U ⊆ P.G := fun _ e => (T.sub e).1
  have sf : ∑ i ∈ P.G, flag U i = U.card := by
    rw [← sum_flag U]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ ng => if_neg (fun m => ng (subU m)))
  refine ⟨?_,?_,?_⟩
  · rw [← sf,← Finset.sum_add_distrib]
    simp_rw [fun i => (T.counts i).1]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ f
    simp [height,f]
  · simp_rw [fun i => (T.counts i).2.1]
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 1
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ f
    simp [bcount,Jump.b,f]
  · simp_rw [fun i => (T.counts i).2.2]
    simp only [flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 1

theorem own (E : P.Event q t h X i j r) (g : u ∈ P.G) :
    h + net P q t h X a u + P.rho u - (flag U u : ℝ) ≤
      BidFirst.bill P u (transfer P q t h X a U u) := by
  by_cases c : X u = none
  · rw [transfer,if_pos c,cb_bill,netTitle E a c]
    push_cast; linarith only [Nat.cast_nonneg (flag U u) (α:=ℝ)]
  rw [transfer,if_neg c,ab_bill]
  push_cast
  linarith only [T.countR u,height_own E a g c]

theorem base (E : P.Event q t h X i j r) (g : u ∈ P.G) :
    h + net P q t h X a u + P.rho u - 1 ≤
      BidFirst.bill P u (transfer P q t h X a U u) := by
  have f : (flag U u : ℝ) ≤ 1 := by exact_mod_cast flag_le U u
  linarith only [f,T.own E g]

end Released
end EFX.Board.Selection
