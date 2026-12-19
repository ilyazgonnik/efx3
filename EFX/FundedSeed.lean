import EFX.FundedData

noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {saved bonus q r b w y m e l : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Y : Allocation ι} {Z V : Finset ι}

omit [DecidableEq ι] in
theorem ac_bill (P : Board ι) (u : ι) :
    BidFirst.bill P u (triple 0 1 2 1 0 1) = 1 + P.K u := by
  simp [BidFirst.bill,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd]

omit [DecidableEq ι] in
theorem ac_safe {L : ℝ} (one : 1 ≤ L) (title : P.K u ≤ L) :
    Safe P u L (triple 0 1 2 1 0 1) := by
  unfold Safe
  rw [ac_bill]
  refine ⟨by linarith only [title,P.one_R u],?_⟩
  intro p pos
  rcases BidFirst.labels.cover p with rfl|rfl|rfl
  · simp only [row,if_true]
    linarith only [title]
  · simp [BidFirst.labels.snd] at pos
  simp only [row,show (2:Good) ≠ 0 by decide,show (2:Good) ≠ 1 by decide,if_false]
  exact add_le_add one le_rfl

namespace Ready
variable (A : Ready P q t h X i j r a saved bonus b w y m e d Z V Y)
include A

theorem donor_bill :
    BidFirst.bill P d (funded P h Z V d Y b y d) =
      (⌈h⌉₊:ℝ)-b+(y:ℝ)*P.rho d := by
  rw [funded,if_neg A.donor,if_neg A.roster.openD,if_pos rfl,ab_bill,Nat.cast_sub A.depth]

theorem other_F (o : u ∉ P.G) (ne : u ≠ d) :
    (⌈h⌉₊:ℝ) + P.surplus q t h u ≤ BidFirst.bill P u (funded P h Z V d Y b y u) := by
  rw [funded,if_neg o]
  by_cases z : u ∈ Z
  · rw [if_pos z,ac_bill,← A.roster.entitled u z,netF _ _ _ _ _ o]
    linarith only [ceilGap A.toEvent]
  have f := A.roster.free u o z ne
  rw [netF _ _ _ _ _ o] at f
  rw [if_neg z,if_neg ne,ab_bill,f,Nat.cast_add,Nat.cast_zero,zero_mul,add_zero,add_zero]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem outside_F (o : u ∉ P.G) (off : u ∉ active P Z V) :
    h + 1 + P.surplus q t h u ≤ BidFirst.bill P u (funded P h Z V d Y b y u) := by
  rw [funded,if_neg o]
  by_cases z : u ∈ Z
  · rw [if_pos z,ac_bill,← A.roster.entitled u z,netF _ _ _ _ _ o]
    linarith
  have v : u ∈ V := by
    by_contra out
    exact off (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr o,z⟩,out⟩)
  have ne := (A.notV u v).1
  have f := A.roster.free u o z ne
  rw [netF _ _ _ _ _ o] at f
  rw [if_neg z,if_neg ne,ab_bill,f,flag,if_pos v,Nat.cast_add,Nat.cast_one,Nat.cast_zero,
    zero_mul,add_zero,add_zero]
  exact add_le_add (Nat.le_ceil h) le_rfl

theorem all_F (o : u ∉ P.G) :
    h + P.surplus q t h u ≤ BidFirst.bill P u (funded P h Z V d Y b y u) := by
  by_cases eq : u = d
  · subst u
    rw [A.donor_bill]
    have pay := A.meets
    unfold target at pay
    linarith only [pay]
  exact (add_le_add (Nat.le_ceil h) le_rfl).trans (A.other_F o eq)

theorem all_G (g : u ∈ P.G) :
    h + net P q t h X a u + (if m+bonus = 0 then 1 else 0) ≤
      BidFirst.bill P u (funded P h Z V d Y b y u) := by
  rw [funded,if_pos g]
  split
  · next e => linarith only [A.layerG.full (by omega) u g,rhoG g]
  linarith only [A.layerG.own u g,rhoG g]

theorem paid (u : ι) :
    h + net P q t h X a u ≤ BidFirst.bill P u (funded P h Z V d Y b y u) := by
  by_cases g : u ∈ P.G
  · exact (le_add_of_nonneg_right (by split <;> norm_num : (0:ℝ) ≤ if m+bonus = 0 then 1 else 0)).trans (A.all_G g)
  rw [netF _ _ _ _ _ g]
  exact A.all_F g

theorem plus (positive : 0 < e) (u : ι) :
    (⌈h⌉₊:ℝ) ≤ BidFirst.bill P u (funded P h Z V d Y b y u) := by
  by_cases g : u ∈ P.G
  · have k := A.all_G g
    rw [if_pos (A.upper positive)] at k
    linarith only [k,ceilGap A.toEvent,A.support.nn u]
  by_cases eq : u = d
  · subst u
    rw [A.donor_bill]
    linarith only [A.high positive,P.surplus_nn q t h d]
  exact (le_add_of_nonneg_right (P.surplus_nn q t h u)).trans (A.other_F g eq)

theorem pay_G (g : v ∈ P.G) (u : ι) :
    Safe P u (BidFirst.bill P u (funded P h Z V d Y b y u)) (funded P h Z V d Y b y v) := by
  rw [show funded P h Z V d Y b y v = Y v by rw [funded,if_pos g]]
  by_cases gu : u ∈ P.G
  · rw [funded,if_pos gu]
    exact A.layerG.guard u gu v g
  refine A.layerG.outer u gu _ (A.all_F gu) ?_ v g
  intro small
  by_cases eq : u = d
  · subst u
    rw [A.donor_bill]
    linarith only [A.pays small]
  linarith only [A.other_F gu eq,A.rounded u gu]


omit A in
theorem count_split (P : Board ι) (h : ℝ) (Z V : Finset ι) (d : ι) (Y : Allocation ι) (b y : ℕ) (p : Good) : supply (funded P h Z V d Y b y) p =
    (∑ k ∈ P.G, Y k p) + ∑ k ∈ P.Gᶜ, funded P h Z V d Y b y k p := by
  rw [supply,← Finset.sum_add_sum_compl P.G]
  congr 1
  exact Finset.sum_congr rfl fun u g => by rw [funded,if_pos g]

theorem titles : (P.Gᶜ ∩ Z).card = (P.Gᶜ ∩ owners X).card := by
  have x := Finset.card_sdiff_add_card_inter P.Gᶜ Z
  have z := Finset.card_sdiff_add_card_inter P.Gᶜ (owners X)
  rw [A.roster.count] at x
  omega

theorem a_count :
    supply (funded P h Z V d Y b y) 0 + b + m + saved =
      cost P q t h X a + (P.Gᶜ ∩ owners X).card + e := by
  have eq (u : ι) : (if u ∈ P.Gᶜ then funded P h Z V d Y b y u 0 else 0) +
      b * flag {d} u = ⌈h⌉₊ * flag (P.Gᶜ \ Z) u + flag (P.Gᶜ ∩ Z) u + flag V u := by
    by_cases g : u ∈ P.G
    · have v : u ∉ V := fun k => (A.notV u k).2.1 g
      have ne : u ≠ d := fun e => A.donor (e ▸ g)
      simp [flag,g,v,ne]
    by_cases z : u ∈ Z
    · have v : u ∉ V := fun k => (A.notV u k).2.2 z
      have ne : u ≠ d := fun e => A.roster.openD (e ▸ z)
      simp [flag,g,v,ne,z,funded,BidFirst.labels.fst]
    by_cases ne : u = d
    · have v : u ∉ V := fun k => (A.notV u k).1 ne
      subst u
      simp [flag,g,v,z,funded,ab,BidFirst.labels.fst,Nat.sub_add_cancel A.depth]
    simp [flag,g,z,ne,funded,ab,BidFirst.labels.fst]
  have k := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) (fun u _ => eq u)
  have fe : Finset.univ.filter (fun i => i ∈ P.Gᶜ) = P.Gᶜ := by ext; simp
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_flag,Finset.card_singleton,mul_one,
    ← Finset.sum_filter,fe,A.roster.count,A.titles,A.card] at k
  rw [count_split,cost,← A.layerG.A,Nat.mul_comm (P.Gᶜ \ owners X).card]
  omega

theorem b_count :
    supply (funded P h Z V d Y b y) 1 = Jump.B P.G q X + P.G.card + bonus + y := by
  rw [count_split,A.layerG.B]
  congr 1
  have eq (u : ι) (f : u ∈ P.Gᶜ) : funded P h Z V d Y b y u 1 = if u = d then y else 0 := by
    have o := Finset.mem_compl.mp f
    by_cases k : u = d
    · subst u
      simp [funded,o,A.roster.openD,ab,BidFirst.labels.snd]
    by_cases hz : u ∈ Z <;> simp [funded,o,k,hz,ab,BidFirst.labels.snd]
  rw [Finset.sum_congr rfl eq]
  simp [A.donor]

theorem c_count :
    supply (funded P h Z V d Y b y) 2 = P.s 2 := by
  rw [count_split,A.layerG.C]
  have eq (u : ι) (f : u ∈ P.Gᶜ) : funded P h Z V d Y b y u 2 = if u ∈ Z then 1 else 0 := by
    rw [funded,if_neg (Finset.mem_compl.mp f)]
    by_cases z : u ∈ Z
    · simp [z,BidFirst.labels.thd]
    rw [if_neg z,if_neg z]
    split <;> exact BidFirst.labels.thd _ _ _
  rw [Finset.sum_congr rfl eq,← Finset.sum_filter]
  have fe : P.Gᶜ.filter (fun u => u ∈ Z) = P.Gᶜ ∩ Z := by ext; simp
  have total : (P.G ∩ owners X).card + (P.Gᶜ ∩ owners X).card = P.s 2 := by
    rw [Finset.inter_comm,Finset.inter_comm P.Gᶜ,← Finset.sdiff_eq_inter_compl,
      Nat.add_comm,Finset.card_sdiff_add_card_inter]
    exact (EFX.Board.c_count X).symm.trans A.copies
  rw [fe,Finset.sum_const,smul_eq_mul,mul_one,A.titles]
  exact total


end Ready
end EFX.Board.Selection
