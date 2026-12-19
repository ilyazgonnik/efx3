import EFX.BidFirstSafe

/-! Physical positions and inventory accounting, including transfer of a
title to the tied F bidder and the exceptional lower F positions. -/
noncomputable section
namespace EFX.Board.BidFirst
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j : ι}

structure Roster (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (d : ι) (Z : Finset ι) : Prop where
  outside : d ∉ P.G
  openD : d ∉ Z
  G : ∀ u ∈ P.G, u ∈ Z ↔ X u = none
  entitled : ∀ u ∈ Z, h + net P q t h X a u = P.K u
  free : ∀ u ∉ P.G, u ∉ Z → u ≠ d → net P q t h X a u = 0
  quota : Z.card = P.s 2
  count : (P.Gᶜ \ Z).card = (P.Gᶜ \ owners X).card

variable {Z U V : Finset ι} {d u : ι} {n z : ℕ}

theorem roster_exists (E : P.Event q t h X i j r) (a : ℝ) (f : d ∉ P.G) :
    ∃ Z, Roster P q t h X a d Z := by
  have c : (owners X).card = P.s 2 := (c_count X).symm.trans E.copies
  by_cases m : d ∈ owners X
  · let Z := insert j ((owners X).erase d)
    have jn : j ∉ owners X := by simp [E.ordinary]
    have dj : d ≠ j := by intro e; subst d; exact jn m
    have count : Z.card = P.s 2 := by
      unfold Z
      have ne : j ∉ (owners X).erase d := by simp [jn]
      rw [Finset.card_insert_of_notMem ne,Finset.card_erase_of_mem m]
      have p := P.copies
      omega
    have g (u : ι) (b : u ∈ P.G) : u ∈ Z ↔ X u = none := by
      have uj : u ≠ j := fun e => E.outside (e ▸ b)
      have ud : u ≠ d := fun e => f (e ▸ b)
      simp [Z,uj,ud]
    refine ⟨Z,f,by simp [Z,dj],g,?_,?_,count,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with e | e
      · subst u; exact netGate E a
      exact netTitle E a ((mem_owners X _).mp (Finset.mem_erase.mp e).2)
    · intro u e k y
      apply netOrd E a e
      exact fun h => k (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨y,(mem_owners X _).mpr h⟩))
    · have z : P.G \ Z = P.G \ owners X := by
        ext u
        by_cases b : u ∈ P.G
        · simp [b,g u b]
        · simp [b]
      have s := P.partition Z
      have p := P.partition (owners X)
      rw [z,count] at s
      omega
  refine ⟨owners X,f,m,fun _ _ => mem_owners _ _,?_,?_,c,rfl⟩
  · exact fun l b => netTitle E a ((mem_owners X _).mp b)
  · exact fun l b x _ => netOrd E a b (fun h => x ((mem_owners X _).mpr h))

def initial (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (d : ι) (Z U V : Finset ι) (n z : ℕ) (u : ι) : Bundle :=
  if u ∈ Z then cb (flag U u)
  else if u ∈ P.G then ab (height P q t h X a u) (bcount P q X u)
  else if u = d then ab (⌈h⌉₊ - n) z
  else ab (⌈h⌉₊ - flag V u) 0

namespace Roster
variable (A : Roster P q t h X a d Z)
include A

theorem pos : d ∈ P.Gᶜ \ Z :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr A.outside,A.openD⟩

theorem aCount (U : Finset ι) (z : ℕ) (cap : n ≤ ⌈h⌉₊) (hp : 1 ≤ ⌈h⌉₊)
    (sub : V ⊆ (P.Gᶜ \ Z).erase d) :
    supply (initial P q t h X a d Z U V n z) 0 + n + V.card =
      cost P q t h X a := by
  have eq (u : ι) :
      initial P q t h X a d Z U V n z u 0 + n * flag {d} u + flag V u =
        flag (P.Gᶜ \ Z) u * ⌈h⌉₊ + height P q t h X a u := by
    have v : u ∈ V → u ≠ d ∧ u ∉ P.G ∧ u ∉ Z := by
      intro m
      obtain ⟨ud,w⟩ := Finset.mem_erase.mp (sub m)
      obtain ⟨l,f⟩ := Finset.mem_sdiff.mp w
      exact ⟨ud,Finset.mem_compl.mp l,f⟩
    by_cases g : u ∈ P.G
    · have e : u ≠ d := fun eq => A.outside (eq ▸ g)
      have w : u ∉ V := fun m => (v m).2.1 g
      by_cases c : u ∈ Z
      · simp [initial,flag,c,cb,labels.fst,height,(A.G u g).mp c,g,e,w]
      · simp [initial,flag,c,ab,labels.fst,g,e,w]
    by_cases c : u ∈ Z
    · have e : u ≠ d := fun eq => A.openD (eq ▸ c)
      have w : u ∉ V := fun m => (v m).2.2 c
      simp [initial,flag,c,cb,labels.fst,height,g,e,w]
    by_cases e : u = d
    · have w : u ∉ V := fun m => (v m).1 e
      simp [initial,flag,ab,labels.fst,height,e,A.outside,A.openD,
        show d ∉ V by rwa [← e],Nat.sub_add_cancel cap]
    have b := (flag_le V u).trans hp
    simp [initial,c,ab,labels.fst,height,g,e,
      show flag {d} u = 0 by simp [flag,e],
      show flag (P.Gᶜ \ Z) u = 1 by simp [flag,g,c],Nat.sub_add_cancel b]
  have k := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) (fun u _ => eq u)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sum_flag,
    Finset.card_singleton,mul_one,A.count] at k
  exact k

theorem bCount (n z : ℕ) (V : Finset ι) (sub : U ⊆ Z) :
    supply (initial P q t h X a d Z U V n z) 1 = Jump.B P.G q X + z + U.card := by
  have eq (u : ι) : initial P q t h X a d Z U V n z u 1 =
      bcount P q X u + z * flag {d} u + flag U u := by
    by_cases c : u ∈ Z
    · have e : u ≠ d := fun eq => A.openD (eq ▸ c)
      by_cases g : u ∈ P.G
      · simp [initial,c,cb,labels.snd,g,e,flag,bcount,Jump.b,(A.G u g).mp c]
      · simp [initial,c,cb,labels.snd,g,e,flag,bcount,Jump.b]
    have w : u ∉ U := fun m => c (sub m)
    by_cases g : u ∈ P.G
    · have e : u ≠ d := fun eq => A.outside (eq ▸ g)
      simp [initial,c,ab,labels.snd,g,e,flag,w]
    by_cases e : u = d
    · subst u
      simp [initial,c,ab,labels.snd,g,flag,w,bcount,Jump.b]
    simp [initial,c,ab,labels.snd,g,e,flag,w,bcount,Jump.b]
  simp only [supply,eq,Finset.sum_add_distrib,← Finset.mul_sum,sum_flag,
    Finset.card_singleton,mul_one]
  rfl

theorem cCount (n z : ℕ) (U V : Finset ι) :
    supply (initial P q t h X a d Z U V n z) 2 = P.s 2 := by
  have eq (u : ι) : initial P q t h X a d Z U V n z u 2 = flag Z u := by
    by_cases c : u ∈ Z
    · simp [initial,c,cb,labels.thd,flag]
    by_cases g : u ∈ P.G
    · simp [initial,c,ab,labels.thd,flag,g]
    by_cases e : u = d
    · subst u; simp [initial,c,ab,labels.thd,flag,g]
    simp [initial,c,ab,labels.thd,flag,g,e]
  simp only [supply,eq,sum_flag,A.quota]
end Roster
end EFX.Board.BidFirst
