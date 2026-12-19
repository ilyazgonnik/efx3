import EFX.NarrowChoice

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

variable {Z V : Finset ι} {d₀ : ι} {e : ℕ}

def seat (P : Board ι) (q : ℕ) (Z V : Finset ι) (b : ι) (e z : ℕ) (l : ι) :=
  if l ∈ Z then cb 0 else if l ∈ P.G then ab 0 (q+1) else if l = b then ab (q+1-e) z
  else if l ∈ V then ab q 1 else ab (q+1) 0

structure Seats (L : P.Ladder q t h X i j r a p d) (n R : ℕ) (Z V : Finset ι)
    (b : ι) (e z : ℕ) : Prop extends Base L n R, Roster P q t h X a b Z where
  sub : V ⊆ (P.Gᶜ \ Z).erase b
  countA : n = e + V.card
  countB : z + V.card ≤ R
  posE : 0 < e

namespace Seats
variable (S : Seats L n R Z V b e z)
include S

theorem eqb : seat P q Z V b e z b = ab (q+1-e) z := by simp [seat,S.openD,S.outside]
theorem nv : b ∉ V := fun k => (Finset.mem_erase.mp (S.sub k)).1 rfl

theorem part {l : ι} (m : l ∈ V) : l ≠ b ∧ l ∉ P.G ∧ l ∉ Z := by
  obtain ⟨ne,c⟩ := Finset.mem_erase.mp (S.sub m)
  obtain ⟨f,g⟩ := Finset.mem_sdiff.mp c
  exact ⟨ne,Finset.mem_compl.mp f,g⟩

theorem smallE : e ≤ q := by
  have := S.toBase.boundR
  have := S.countA
  have := S.small
  omega

theorem first : supply (seat P q Z V b e z) 0 = P.s 0 := by
  have h (l : ι) : seat P q Z V b e z l 0 + e * flag {b} l + flag V l =
      flag (P.Gᶜ \ Z) l * (q+1) := by
    by_cases y : l = b
    · subst l
      simp [S.eqb,ab,BidFirst.labels.fst,flag,S.nv,S.outside,S.openD,Nat.sub_add_cancel
        (S.smallE.trans (Nat.le_succ _))]
    by_cases v : l ∈ V
    · obtain ⟨_,g,c⟩ := S.part v
      simp [seat,c,g,v,y,flag,ab,BidFirst.labels.fst]
    by_cases c : l ∈ Z
    · simp [seat,c,v,y,flag,cb,BidFirst.labels.fst]
    by_cases g : l ∈ P.G <;> simp [seat,c,g,v,y,flag,ab,BidFirst.labels.fst]
  have eq := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) (fun l _ => h l)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sum_flag,
    Finset.card_singleton,mul_one,S.count] at eq
  have stock := S.stockA
  unfold Ladder.fset at stock
  unfold supply
  have := S.countA
  omega

theorem second : supply (seat P q Z V b e z) 1 = L.gset.card*(q+1)+z+V.card := by
  have h (l : ι) : seat P q Z V b e z l 1 =
      flag (P.G \ Z) l * (q+1) + z*flag {b} l + flag V l := by
    by_cases y : l = b
    · subst l; simp [S.eqb,ab,BidFirst.labels.snd,flag,S.nv,S.outside,S.openD]
    by_cases v : l ∈ V
    · obtain ⟨_,g,c⟩ := S.part v
      simp [seat,c,g,v,y,flag,ab,BidFirst.labels.snd]
    by_cases c : l ∈ Z
    · simp [seat,c,v,y,flag,cb,BidFirst.labels.snd]
    by_cases g : l ∈ P.G <;> simp [seat,c,g,v,y,flag,ab,BidFirst.labels.snd]
  have eq : P.G \ Z = L.gset := by
    ext u
    by_cases g : u ∈ P.G
    · simp [Ladder.gset,g,S.G u g]
    simp [Ladder.gset,g]
  unfold supply
  rw [Finset.sum_congr rfl (fun l _ => h l)]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sum_flag,
    Finset.card_singleton,mul_one,eq]

theorem third : supply (seat P q Z V b e z) 2 = P.s 2 := by
  have h (l : ι) : seat P q Z V b e z l 2 = flag Z l := by
    unfold seat flag; split_ifs <;> simp only [ab,cb,BidFirst.labels.thd]
  rw [supply,Finset.sum_congr rfl (fun l _ => h l),sum_flag,S.quota]

omit S in
theorem noA (l : ι) (g : l ∈ P.G) : seat P q Z V b e z l 0 = 0 := by
  by_cases c : l ∈ Z <;> simp [seat,g,c,cb,ab,BidFirst.labels.fst]

theorem win (l : ι) (g : l ∈ P.G) :
    h + L.net l ≤ BidFirst.bill P l (seat P q Z V b e z l) := by
  rw [seat]
  by_cases c : l ∈ Z
  · rw [if_pos c,cb_bill,Nat.cast_zero,zero_mul,zero_add]
    exact (S.entitled _ c).le
  rw [if_neg c,if_pos g,ab_bill,Nat.cast_zero,zero_add,Nat.cast_add,Nat.cast_one]
  exact (S.toBase.raised g (fun e => c ((S.G l g).mpr e))).le

end Seats

end EFX.Board.Narrow
