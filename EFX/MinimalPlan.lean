import EFX.BidFirstMain
import EFX.ActiveMenu

/-! A complete accounting of mixed, titled and ordinary positions. -/
noncomputable section
namespace EFX.Board.Minimal
open Dense BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r y d M n : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j b u v : ι}
variable {B : ι → ℕ} {C Z V : Finset ι} {π σ : ι → ℝ}

variable {x : ι → ℕ} {U : Finset ι} {m z e : ℕ} {l w : ℝ}

def Fcost (P : Board ι) (X : ι → Jump.Pick) (h : ℝ) (m : ℕ) :=
  (P.Gᶜ \ owners X).card * ⌈h⌉₊ + P.Gᶜ.card*m

def plan (P : Board ι) (B : ι → ℕ) (C : Finset ι) (h : ℝ) (m : ℕ)
    (b : ι) (Z U V : Finset ι) (z e : ℕ) (x : ι → ℕ) (v : ι) : Bundle :=
  if v ∈ P.G then activeBase B C v + parcel (x v) 0
  else if v ∈ Z then cb 0 + parcel (m + flag U v) 0
  else if v = b then ab (⌈h⌉₊ + m + flag V v - e) z
  else ab (⌈h⌉₊ + m + flag V v) 0

omit [Fintype ι] in
theorem split_card (G Z : Finset ι) :
    (G \ Z).card + (G ∩ Z).card = G.card := by
  rw [add_comm,Finset.card_inter_add_card_sdiff]

theorem title_card (T : Roster P q t h X a b Z) :
    (P.Gᶜ ∩ Z).card = (P.Gᶜ ∩ owners X).card := by
  have k := split_card P.Gᶜ Z
  rw [T.count] at k
  exact Nat.add_left_cancel (k.trans (split_card P.Gᶜ (owners X)).symm)

theorem plan_a (T : Roster P q t h X a b Z)
    (s : U ⊆ P.Gᶜ ∩ Z) (v : V ⊆ P.Gᶜ \ Z) (cap : e ≤ ⌈h⌉₊)
    (B : ι → ℕ) (C : Finset ι) (m z : ℕ) (x : ι → ℕ) :
    supply (plan P B C h m b Z U V z e x) 0 + e =
      Fcost P X h m + U.card + V.card + ∑ u ∈ P.G, x u := by
  have point (u : ι) :
      plan P B C h m b Z U V z e x u 0 + flag {b} u * e =
      flag (P.Gᶜ \ Z) u * ⌈h⌉₊ + flag P.Gᶜ u * m +
        flag U u + flag V u + (if u ∈ P.G then x u else 0) := by
    by_cases g : u ∈ P.G
    · have ne : u ≠ b := fun h => T.outside (h ▸ g)
      have ou : u ∉ U := fun p => Finset.mem_compl.mp (Finset.mem_inter.mp (s p)).1 g
      have ov : u ∉ V := fun p => Finset.mem_compl.mp (Finset.mem_sdiff.mp (v p)).1 g
      by_cases c : u ∈ C <;>
        simp [plan,g,activeBase,c,ab,cb,BidFirst.labels.fst,parcel,flag,ne,ou,ov]
    by_cases c : u ∈ Z
    · have ne : u ≠ b := fun h => T.openD (h ▸ c)
      have ov : u ∉ V := fun p => (Finset.mem_sdiff.mp (v p)).2 c
      simp [plan,g,c,cb,BidFirst.labels.fst,parcel,flag,ne,ov]
    have ou : u ∉ U := fun p => c (Finset.mem_inter.mp (s p)).2
    by_cases k : u = b
    · simp [plan,k,ab,BidFirst.labels.fst,flag,T.outside,T.openD,show b ∉ U by rwa [← k]]
      omega
    simp [plan,g,c,k,ab,BidFirst.labels.fst,flag,ou]
  have eq := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) (fun u _ => point u)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,sum_flag,Finset.card_singleton,
    one_mul,T.count,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at eq
  exact eq

theorem plan_b (T : Roster P q t h X a b Z)
    (B : ι → ℕ) (C : Finset ι) (U V : Finset ι) (m z e : ℕ) (x : ι → ℕ) :
    supply (plan P B C h m b Z U V z e x) 1 = (∑ u ∈ P.G, B u) + z := by
  have point (u : ι) : plan P B C h m b Z U V z e x u 1 =
      (if u ∈ P.G then B u else 0) + flag {b} u * z := by
    by_cases k : u = b
    · subst u; simp [plan,T.outside,T.openD,ab,BidFirst.labels.snd,flag]
    by_cases g : u ∈ P.G
    · by_cases c : u ∈ C <;> simp [plan,g,activeBase,c,ab,cb,BidFirst.labels.snd,parcel,flag,k]
    by_cases c : u ∈ Z <;> simp [plan,g,c,k,cb,ab,BidFirst.labels.snd,parcel,flag]
  simp only [supply,point,Finset.sum_add_distrib,← Finset.sum_mul,sum_flag,
    Finset.card_singleton,one_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem plan_c (A : P.ActiveMenu q t h X a B C π σ) (T : Roster P q t h X a b Z)
    (U V : Finset ι) (m z e : ℕ) (x : ι → ℕ) :
    supply (plan P B C h m b Z U V z e x) 2 = P.s 2 := by
  have point (u : ι) : plan P B C h m b Z U V z e x u 2 =
      flag C u + flag (P.Gᶜ ∩ Z) u := by
    by_cases g : u ∈ P.G
    · by_cases c : u ∈ C <;> simp [plan,g,activeBase,c,ab,cb,BidFirst.labels.thd,parcel,flag]
    have nc : u ∉ C := fun p => g (A.sub p)
    by_cases c : u ∈ Z
    · simp [plan,g,c,nc,cb,BidFirst.labels.thd,parcel,flag]
    by_cases k : u = b <;> simp [plan,g,c,nc,k,ab,BidFirst.labels.thd,flag,T.outside,T.openD,
      show u = b → b ∉ C from fun e => e ▸ nc]
  have e : P.G ∩ Z = P.G ∩ owners X := by
    ext u
    by_cases g : u ∈ P.G
    · simp [g,T.G u g]
    simp [g]
  have card : (P.G ∩ Z).card + (P.Gᶜ ∩ Z).card = Z.card := by
    rw [Finset.inter_comm P.G,Finset.inter_comm P.Gᶜ,← Finset.sdiff_eq_inter_compl,
      Finset.card_inter_add_card_sdiff]
  simp only [supply,point,Finset.sum_add_distrib,sum_flag,A.copies,← e,card,T.quota]

end EFX.Board.Minimal

