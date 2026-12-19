import EFX.SweepReduction
import EFX.MenuPrice

noncomputable section
namespace EFX.Board
open Quota

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)

def gap (i : ι) := P.K i - P.d * P.R i

structure Ready (U S : Finset ι) (p y : ℝ) : Prop where
  sub : U ⊆ P.G
  priced : Priced Finset.univ P.R P.gap U S p y
  lb : 1 + y ≤ p
  A : P.d * (P.Gᶜ \ S).card ≤ P.s 0
  B : P.d * (P.G \ S).card + U.card = P.s 1
  C : S.card = P.s 2

theorem partition (S : Finset ι) :
    (P.Gᶜ \ S).card + (P.G \ S).card + S.card = Fintype.card ι := by
  have a : P.Gᶜ \ S = Sᶜ \ P.G := by ext i; simp [and_comm]
  have b : P.G \ S = Sᶜ ∩ P.G := by ext i; simp [and_comm]
  rw [a,b,Finset.card_sdiff_add_card_inter,Nat.add_comm,Finset.card_add_card_compl]

variable {P} {t p y : ℝ} {X : ι → Jump.Pick} {U S T Z : Finset ι}

omit [DecidableEq ι] in
theorem score_at_depth (P : Board ι) (t : ℝ) (i : ι) :
    P.score P.d t i = min (P.gap i + P.d) (P.gap i + P.d - P.R i + t) := by
  have h : P.baseScore P.d i = P.gap i + P.d := by unfold baseScore gap; ring
  rw [score,h]

theorem Cut.eligible (H : P.Cut t X) (i : ι) (hi : i ∈ owners X) :
    0 ≤ P.gap i ∧ gain P.R P.gap i ≤ t := by
  have o := H.choice i
  rw [(mem_owners X i).mp hi,allowed,P.score_at_depth] at o
  obtain ⟨a,b⟩ := le_min_iff.mp o
  have nn : 0 ≤ P.gap i := by linarith
  unfold gain
  rw [max_eq_right nn]
  exact ⟨nn,by linarith⟩

theorem Cut.low (H : P.Cut t X) (i : ι) (ni : i ∉ uppers X) (no : i ∉ owners X) :
    P.R i ≤ t ∧ P.gap i ≤ 0 := by
  have l : X i = some false := by
    cases e : X i with
    | none => exact (no ((mem_owners X i).mpr e)).elim
    | some z =>
      cases z with
      | false => rfl
      | true => exact (ni ((mem_uppers X i).mpr e)).elim
  have a := H.choice i
  rw [l,allowed] at a
  have g := a.1
  rw [P.base_active i a.2] at g
  unfold baseScore at g
  exact ⟨a.2,by unfold gap; linarith⟩

theorem Cut.high (H : P.Cut t X) (i : ι) (hi : i ∈ uppers X) :
    i ∈ P.G ∧ t ≤ gain P.R P.gap i := by
  have o := H.choice i
  rw [(mem_uppers X i).mp hi,allowed] at o
  have g := o.1
  rw [P.upper_active i o.2.1] at g
  unfold baseScore at g
  refine ⟨o.2.2,?_⟩
  have e : max 0 (P.gap i) ≤ P.R i - t := by
    unfold gap
    apply max_le <;> linarith only [g,o.2.1]
  unfold gain
  linarith only [e]

theorem Cut.ordinary_top (H : P.Cut t X) : Top P.G (gain P.R P.gap) (uppers X) := by
  refine ⟨fun i hi => (H.high i hi).1,?_⟩
  intro i hi j _ nj
  apply le_trans _ (H.high i hi).2
  by_cases m : j ∈ owners X
  · exact (H.eligible j m).2
  · have e := H.low j nj m
    rw [gain,max_eq_left e.2,sub_zero]
    exact e.1

theorem Cut.combine (H : P.Cut t X) (Q : Priced P.G P.R P.gap U T p y) (lb : 1+y ≤ p) :
    Priced Finset.univ P.R P.gap U ((owners X \ P.G) ∪ T) p y := by
  refine ⟨Q.sign, Finset.subset_univ _,⟨Finset.subset_univ _,?_,?_⟩,Q.upper,?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with w|m
    · obtain ⟨own,out⟩ := Finset.mem_sdiff.mp w
      have nu : i ∉ U := fun g => out (Q.inside g)
      rw [cost,if_neg nu]
      exact (H.eligible i own).1
    · exact Q.accept.take i m
  · intro i _ hi
    by_cases g : i ∈ P.G
    · exact Q.accept.leave i g (fun mem => hi (Finset.mem_union_right _ mem))
    have ne : i ∉ owners X := fun e => hi (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨e,g⟩))
    have nu : i ∉ U := fun m => g (Q.inside m)
    rw [cost,if_neg nu]
    exact (H.low i (fun e => g (H.high i e).1) ne).2
  · intro i _ nu
    by_cases g : i ∈ P.G
    · exact Q.lower i g nu
    rw [bid,gain,P.outside g]
    exact max_le (by linarith only [lb,Q.sign])
      (by linarith only [lb,le_max_left 0 (P.gap i)])

theorem Cut.ready [Nonempty ι] (H : P.Cut t X) (I : P.Input Z p)
    (short : P.s 1 < (P.d+1) * (P.G \ Z).card) :
    ∃ U S a b, P.Ready U S a b := by
  let W := owners X
  let m := (P.G \ W).card
  let e := P.s 1 - P.d*m
  have more : (P.G \ Z).card ≤ m := H.count I.sectionAt
  have room : e < m := by
    have h := lt_of_lt_of_le short (Nat.mul_le_mul_left (P.d+1) more)
    have pos : 0 < m := by
      by_contra! hm
      have mz := Nat.eq_zero_of_le_zero hm
      rw [mz,mul_zero] at h
      exact (Nat.not_lt_zero _ h)
    rw [Nat.succ_mul] at h
    unfold e
    omega
  have c : m + (W ∩ P.G).card = P.G.card := by
    rw [Finset.inter_comm W]
    exact Finset.card_sdiff_add_card_inter P.G W
  have inc : P.d*m + (uppers X).card < P.s 1 := by
    have h := H.short
    rwa [b_count H.choice] at h
  have sub : W ∩ P.G ⊆ P.G := fun _ a => (Finset.mem_inter.mp a).2
  have pos : ∀ i ∈ W ∩ P.G, 0 ≤ P.gap i := fun i a =>
    (H.eligible i (Finset.mem_inter.mp a).1).1
  have lower : ∀ i ∈ P.G, i ∉ uppers X → i ∉ W ∩ P.G → P.gap i ≤ 0 :=
    fun i g nu no => (H.low i nu (fun w => no (Finset.mem_inter.mpr ⟨w,g⟩))).2
  obtain ⟨y,U,T,hy,cu,top,ct,acc⟩ :=
    surcharge (e := e) (k := (W ∩ P.G).card) (by omega : e ≤ P.G.card) rfl sub pos
      H.ordinary_top (by unfold e; omega) lower
  obtain ⟨a,Q⟩ := price_exists top acc hy (by omega)
  have lb := Q.lower_bound (fun i _ => P.one_R i) (by omega)
  let S := (W \ P.G) ∪ T
  have aG : P.G ∩ S = T := by
    ext i
    constructor
    · intro h
      obtain ⟨g,mem⟩ := Finset.mem_inter.mp h
      rcases Finset.mem_union.mp mem with z|z
      · exact ((Finset.mem_sdiff.mp z).2 g).elim
      · exact z
    · exact fun h => Finset.mem_inter.mpr ⟨acc.sub h,Finset.mem_union_right _ h⟩
  have aW : W.card = P.s 2 := (c_count X).symm.trans H.quota
  have aS : S.card = P.s 2 := by
    have dis : Disjoint (W \ P.G) T :=
      Finset.disjoint_left.mpr fun _ w z => (Finset.mem_sdiff.mp w).2 (acc.sub z)
    unfold S
    rw [Finset.card_union_of_disjoint dis,ct,
      Finset.card_sdiff_add_card_inter,aW]
  have gm : (P.G \ S).card = m := by
    have z := Finset.card_sdiff_add_card_inter P.G S
    rw [aG,ct] at z
    omega
  refine ⟨U,S,a,y,Q.inside,H.combine Q lb,lb,?_,?_,aS⟩
  · have z := P.partition Z
    have w := P.partition S
    rw [aS,gm] at w
    rw [I.rem.count] at z
    have le : (P.Gᶜ \ S).card ≤ (P.Gᶜ \ Z).card := by omega
    exact (Nat.mul_le_mul (Nat.le_succ P.d) le).trans I.largeA.le
  · rw [gm,cu]
    exact Nat.add_sub_of_le (by omega)

end EFX.Board
