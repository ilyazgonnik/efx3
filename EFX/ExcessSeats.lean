import EFX.ExcessData

noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Z A B : Finset ι} {Y : Allocation ι}

omit [Fintype ι] in
theorem sum_flag_in (U V : Finset ι) : (∑ u ∈ U, flag V u) = (U ∩ V).card := by
  simp only [flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 1

omit [Fintype ι] in
theorem count_in {U V : Finset ι} (sub : V ⊆ U) : (∑ u ∈ U, flag V u) = V.card := by
  rw [sum_flag_in,Finset.inter_eq_right.mpr sub]

namespace Seats
variable (T : Seats P q t h X a d Z A B)
include T

theorem titles : (P.Gᶜ ∩ Z).card = (P.Gᶜ ∩ owners X).card := by
  have a := Finset.card_sdiff_add_card_inter P.Gᶜ Z
  rw [T.count] at a
  have b := Finset.card_sdiff_add_card_inter P.Gᶜ (owners X)
  omega

theorem full (all : A.card + B.card = (P.Gᶜ ∩ owners X).card) (f : u ∉ P.G) (c : u ∈ Z) :
    u ∈ A ∨ u ∈ B := by
  apply Finset.mem_union.mp
  have eq : A ∪ B = P.Gᶜ ∩ Z := Finset.eq_of_subset_of_card_le
    (Finset.union_subset T.left T.right) (by rw [Finset.card_union_of_disjoint T.split,T.titles,all])
  rw [eq]
  exact Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr f,c⟩

theorem stockA (small : n ≤ ⌈h⌉₊) (y : ℕ) :
    (∑ u ∈ P.Gᶜ, slot h n y d Z A B u 0) + n =
      (P.Gᶜ \ owners X).card*⌈h⌉₊ + A.card := by
  have eq (u : ι) (f : u ∈ P.Gᶜ) :
      slot h n y d Z A B u 0 + flag {d} u*n =
      flag (P.Gᶜ \ Z) u*⌈h⌉₊ + flag A u := by
    by_cases c : u ∈ Z
    · have ne : u ≠ d := fun e => T.openD (e ▸ c)
      simp [slot,pair,BidFirst.labels.fst,flag,c,ne]
    have m : u ∉ A := fun b => c (Finset.mem_inter.mp (T.left b)).2
    have g := Finset.mem_compl.mp f
    by_cases e : u = d
    · subst u
      simp [slot,ab,BidFirst.labels.fst,flag,c,g,m,Nat.sub_add_cancel small]
    simp [slot,ab,BidFirst.labels.fst,flag,e,c,g,m]
  have ds : ({d} : Finset ι) ⊆ P.Gᶜ := Finset.singleton_subset_iff.mpr
    (Finset.mem_compl.mpr T.outside)
  have s := Finset.sum_congr (rfl : P.Gᶜ = P.Gᶜ) eq
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    count_in ds,Finset.card_singleton,one_mul,count_in Finset.sdiff_subset,T.count,
    count_in (T.left.trans Finset.inter_subset_left)] at s
  exact s

theorem stockB (n y : ℕ) :
    (∑ u ∈ P.Gᶜ, slot h n y d Z A B u 1) = y + B.card := by
  have eq (u : ι) :
      slot h n y d Z A B u 1 = flag {d} u*y + flag B u := by
    by_cases c : u ∈ Z
    · have ne : u ≠ d := fun e => T.openD (e ▸ c)
      simp [slot,pair,BidFirst.labels.snd,flag,c,ne]
    have m : u ∉ B := fun b => c (Finset.mem_inter.mp (T.right b)).2
    by_cases e : u = d
    · subst u
      simp [slot,ab,BidFirst.labels.snd,c,m,flag]
    simp [slot,ab,BidFirst.labels.snd,c,m,flag,e]
  have ds : ({d} : Finset ι) ⊆ P.Gᶜ := Finset.singleton_subset_iff.mpr
    (Finset.mem_compl.mpr T.outside)
  simp only [eq,Finset.sum_add_distrib,← Finset.sum_mul,count_in ds,Finset.card_singleton,one_mul,
    count_in (T.right.trans Finset.inter_subset_left)]

theorem stockC (n y : ℕ) :
    (∑ u ∈ P.Gᶜ, slot h n y d Z A B u 2) = (P.Gᶜ ∩ owners X).card := by
  have eq (u : ι) : slot h n y d Z A B u 2 = flag Z u := by
    by_cases c : u ∈ Z
    · simp [slot,flag,c,pair,BidFirst.labels.thd]
    rw [slot,if_neg c,flag,if_neg c]
    split <;> rw [ab,BidFirst.labels.thd]
  simp only [eq,sum_flag_in,T.titles]

end Seats


omit [DecidableEq ι] in
theorem pair_bill (P : Board ι) (i : ι) (m n : ℕ) :
    BidFirst.bill P i (pair m n) = (m : ℝ) + n*P.rho i + P.K i := by
  simp [pair,BidFirst.bill,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd]

omit [DecidableEq ι] in
theorem pair_safe {L : ℝ} (one : P.R i ≤ L) (title : P.K i ≤ L)
    (room : m+n ≤ 1) : Safe P i L (pair m n) := by
  rcases Nat.eq_zero_or_pos m with z|p
  · subst m
    exact cb_safe (by omega) title one
  have a : m = 1 := by omega
  have b : n = 0 := by omega
  subst m n
  unfold Safe
  rw [pair_bill,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero]
  refine ⟨by linarith only [P.one_R i,title],?_⟩
  intro g e
  rcases BidFirst.labels.cover g with rfl|rfl|rfl
  · simp [row]
    linarith only [title]
  · simp [pair,BidFirst.labels.snd] at e
  simp [row,(P.one_R i).trans one]

structure Window (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (w : ℕ) : Prop where
  bound : controls P q t h X a (w+1)
  cap : w ≤ q

theorem window (E : P.Event q t h X i j r) (D : Transfer P q t h X r a l w m) :
    Window P q t h X a w :=
  ⟨D.bound,by have := E.bound; have := D.stock; omega⟩

theorem bound (E : P.Event q t h X i j r) (D : Window P q t h X a w) :
    P.bidD q t h w ≤ ⌈h⌉₊ := by
  apply (E.bidD_le w).trans
  exact D.cap.trans (ceilQ E)

theorem mixed_G (E : P.Event q t h X i j r) (D : Window P q t h X a w)
    (g : u ∈ P.G) (le : k ≤ w) :
    Safe P u (h+net P q t h X a u) (ab (⌈h⌉₊-P.bidD q t h w) k) := by
  have bid := D.bound.strong E (show k < w+1 by omega) g
  have cap := (E.bidH_inc le).1.trans_lt (E.bidD_upper w)
  rw [target,Nat.cast_add,Nat.cast_one] at cap
  have lim : ((⌈h⌉₊ - P.bidD q t h w : ℕ) : ℝ) + k * P.rho u ≤
      h + net P q t h X a u + 1 := by
    rw [Nat.cast_sub (bound E D)]
    linarith only [cap,bid]
  exact ab_safe (fun _ => lim) (by linarith only [rhoG g,lim])

namespace Probe
variable (T : Probe P q t h w y d)
include T

theorem reaches (E : P.Event q t h X i j r) (D : Window P q t h X a w) :
    h + P.surplus q t h d ≤
      BidFirst.bill P d (ab (⌈h⌉₊-P.bidD q t h w) y) := by
  rw [ab_bill]
  linarith only [T.price,T.wins,targetEq (bound E D)]

theorem mixed_F (E : P.Event q t h X i j r) (D : Window P q t h X a w)
    (f : u ∉ P.G) :
    Safe P u (h+P.surplus q t h u) (ab (⌈h⌉₊-P.bidD q t h w) y) := by
  rcases Nat.eq_zero_or_pos y with eq|pos
  · subst y
    apply a_safe
    rw [Nat.cast_sub (bound E D)]
    linarith only [ceilGap E,P.surplus_nn q t h u,Nat.cast_nonneg (P.bidD q t h w) (α := ℝ)]
  have prev := (E.bidH_ge (y-1) f).trans_lt (T.prev pos)
  rw [Nat.cast_sub (show 1 ≤ y from pos),Nat.cast_one] at prev
  have b := targetEq (bound E D)
  exact ab_safe (fun _ => by linarith only [prev,b,rhoF f]) (by linarith only [prev,b])

theorem extra_F (E : P.Event q t h X i j r) (D : Window P q t h X a w)
    (f : u ∉ P.G) (pos : 0 < y) (less : P.bidH q t h y ≤ P.bidD q t h w)
    {L : ℝ} (pay : (⌈h⌉₊ : ℝ) + P.surplus q t h u ≤ L ∨
      h+P.surplus q t h u+P.rho u ≤ L ∨
      (u = d ∧ BidFirst.bill P u (ab (⌈h⌉₊-P.bidD q t h w) (y+1)) ≤ L)) :
    Safe P u L (ab (⌈h⌉₊-P.bidD q t h w) (y+1)) := by
  have b : ((⌈h⌉₊-P.bidD q t h w : ℕ):ℝ) + y * P.rho u ≤ L := by
    rcases pay with pay|pay|⟨_,pay⟩
    · rw [Nat.cast_sub (bound E D)]
      linarith only [pay,less,E.bidH_ge y f]
    · have e := (T.mixed_F E D f).2 1 (by simpa [ab,BidFirst.labels.snd] using pos)
      rw [ab_bill] at e
      simp only [row,show (1 : Good) ≠ 0 by decide,if_false,if_true] at e
      exact e.trans pay
    · rw [ab_bill,Nat.cast_add,Nat.cast_one] at pay
      linarith only [pay,P.rho_pos u]
  apply ab_safe
  · intro _
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [b,rhoF f]
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [b]

end Probe
end EFX.Board.Selection.Excess



