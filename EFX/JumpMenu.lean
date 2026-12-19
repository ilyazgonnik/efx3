import EFX.BookPrice

/-! The two binary roles at a jump. At any height h, subtract h−q from
the C offer before applying the two-quota price theorem. -/
noncomputable section
namespace EFX.Board
open Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

def shift (P : Board ι) (q : ℕ) (h : ℝ) (a : ι) :=
  P.K a - q * P.R a - (h-q)

structure Menu (P : Board ι) (q : ℕ) (h : ℝ) (U S : Finset ι) (p y : ℝ) : Prop where
  sub : U ⊆ P.G
  priced : Priced Finset.univ P.R (P.shift q h) U S p y
  lb : 1+y ≤ p
  depth : 1 ≤ q
  delta : (q : ℝ) ≤ h
  B : q * (P.G \ S).card + U.card = P.s 1
  C : S.card = P.s 2
  fit : U.card < (P.G \ S).card

variable {p y : ℝ} {U S T : Finset ι}

omit [DecidableEq ι] in
theorem score_shift (P : Board ι) (q : ℕ) (t h : ℝ) (i : ι) :
    P.score q t i = min (P.shift q h i + h) (P.shift q h i + h - P.R i + t) := by
  have e : P.baseScore q i = P.shift q h i + h := by unfold baseScore shift; ring
  rw [score,e]

theorem Book.eligible (H : P.Book q t h X r) (i : ι) (hi : i ∈ owners X) :
    0 ≤ (P.shift q h) i ∧ gain P.R (P.shift q h) i ≤ t := by
  have o := H.choice i
  rw [(mem_owners X i).mp hi,allowed,P.score_shift q t h] at o
  obtain ⟨a,b⟩ := le_min_iff.mp o
  have nn : 0 ≤ (P.shift q h) i := by linarith
  unfold gain
  rw [max_eq_right nn]
  exact ⟨nn,by linarith⟩

theorem Book.low (H : P.Book q t h X r) (i : ι) (ni : i ∉ uppers X) (no : i ∉ owners X) :
    P.R i ≤ t ∧ (P.shift q h) i ≤ 0 := by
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
  exact ⟨a.2,by unfold shift; linarith⟩

theorem Book.high (H : P.Book q t h X r) (i : ι) (hi : i ∈ uppers X) :
    i ∈ P.G ∧ t ≤ gain P.R (P.shift q h) i := by
  have o := H.choice i
  rw [(mem_uppers X i).mp hi,allowed] at o
  have g := o.1
  rw [P.upper_active i o.2.1] at g
  unfold baseScore at g
  refine ⟨o.2.2,?_⟩
  have e : max 0 ((P.shift q h) i) ≤ P.R i - t := by
    unfold shift
    apply max_le <;> linarith only [g,o.2.1]
  unfold gain
  linarith only [e]

theorem Book.ordinary_top (H : P.Book q t h X r) : Top P.G (gain P.R (P.shift q h)) (uppers X) := by
  refine ⟨fun i hi => (H.high i hi).1,?_⟩
  intro i hi j _ nj
  apply le_trans _ (H.high i hi).2
  by_cases m : j ∈ owners X
  · exact (H.eligible j m).2
  · have e := H.low j nj m
    rw [gain,max_eq_left e.2,sub_zero]
    exact e.1

theorem Book.combine (H : P.Book q t h X r) (Q : Priced P.G P.R (P.shift q h) U T p y) (lb : 1+y ≤ p) :
    Priced Finset.univ P.R (P.shift q h) U ((owners X \ P.G) ∪ T) p y := by
  refine ⟨Q.sign, Finset.subset_univ _,⟨Finset.subset_univ _,?_,?_⟩,Q.upper,?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with w|m
    · obtain ⟨own,out⟩ := Finset.mem_sdiff.mp w
      have nu : i ∉ U := fun g => out (Q.inside g)
      rw [Quota.cost,if_neg nu]
      exact (H.eligible i own).1
    · exact Q.accept.take i m
  · intro i _ hi
    by_cases g : i ∈ P.G
    · exact Q.accept.leave i g (fun mem => hi (Finset.mem_union_right _ mem))
    have ne : i ∉ owners X := fun e => hi (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨e,g⟩))
    have nu : i ∉ U := fun m => g (Q.inside m)
    rw [Quota.cost,if_neg nu]
    exact (H.low i (fun e => g (H.high i e).1) ne).2
  · intro i _ nu
    by_cases g : i ∈ P.G
    · exact Q.lower i g nu
    rw [bid,gain,P.outside g]
    exact max_le (by linarith only [lb,Q.sign])
      (by linarith only [lb,le_max_left 0 ((P.shift q h) i)])

theorem Book.priced [Nonempty ι] (H : P.Book q t h X r)
    (short : P.s 1 < (q+1)*(P.G \ owners X).card) :
    ∃ U S a b, P.Menu q h U S a b ∧ (P.Gᶜ \ S).card = (P.Gᶜ \ owners X).card := by
  let W := owners X
  let m := (P.G \ W).card
  let e := P.s 1 - q*m
  have room : e < m := by
    change P.s 1 < (q+1)*m at short
    have pos : 0 < m := by
      by_contra! hm
      rw [Nat.eq_zero_of_le_zero hm,mul_zero] at short
      omega
    rw [Nat.succ_mul] at short
    unfold e
    omega
  have c : m + (W ∩ P.G).card = P.G.card := by
    rw [Finset.inter_comm W]
    exact Finset.card_sdiff_add_card_inter P.G W
  have inc : q*m + (uppers X).card ≤ P.s 1 := by
    unfold m W
    rw [H.cost]
    omega
  have sub : W ∩ P.G ⊆ P.G := fun _ a => (Finset.mem_inter.mp a).2
  have pos : ∀ i ∈ W ∩ P.G, 0 ≤ (P.shift q h) i := fun i a =>
    (H.eligible i (Finset.mem_inter.mp a).1).1
  have lower : ∀ i ∈ P.G, i ∉ uppers X → i ∉ W ∩ P.G → (P.shift q h) i ≤ 0 :=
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
  have aW : W.card = P.s 2 := (c_count X).symm.trans H.copies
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
  refine ⟨U,S,a,y,⟨Q.inside,H.combine Q lb,lb,H.depth,H.base_le,?_,aS,?_⟩,?_⟩
  · rw [gm,cu]
    exact Nat.add_sub_of_le (by omega)
  · rwa [gm,cu]
  · have z := P.partition W
    have w := P.partition S
    rw [aS,gm] at w
    rw [aW] at z
    change (P.Gᶜ \ S).card = (P.Gᶜ \ W).card
    unfold m at *
    omega

end EFX.Board
