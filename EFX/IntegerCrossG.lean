import EFX.IntegerCrossData

noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense IntegerCross
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j u x : ι}
variable {W V : Finset ι}

/-- Output of the integer crossing on G. The F part may rely on every
comparison at its baseline net utility, even when the G floor is tight. -/
structure IntegerCrossG (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (Y : Allocation ι) (save k : ℕ) : Prop where
  A : (∑ i ∈ P.G, Y i 0) + save = ∑ i, height P q t h X a i
  B : (∑ i ∈ P.G, Y i 1) = Jump.B P.G q X + k
  C : (∑ i ∈ P.G, Y i 2) = (P.G ∩ owners X).card
  own : ∀ u ∈ P.G, h + net P q t h X a u ≤ BidFirst.bill P u (Y u)
  guard : ∀ u ∈ P.G, ∀ v ∈ P.G, Safe P u (BidFirst.bill P u (Y u)) (Y v)
  outer : ∀ u ∉ P.G, ∀ v ∈ P.G, Safe P u (h + net P q t h X a u) (Y v)

def oldLower (P : Board ι) (X : ι → Jump.Pick) := P.G.filter fun i => X i = some false

def promote (P : Board ι) (q : ℕ) (h : ℝ) (X : ι → Jump.Pick) (a : ℝ) :=
  active (oldLower P X) P.rho (h-((q:ℝ)-a))

namespace CrossG

abbrev Phase (P : Board ι) (q : ℕ) (h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (W V : Finset ι) (b : ℕ) (β : ℝ) :=
  Stage P.G (oldLower P X) (P.G ∩ owners X) P.rho (h-((q:ℝ)-a)) W V b β

def give (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (W V : Finset ι) (b : ℕ) (u : ι) :=
  if X u = none then cb (flag W u) else
  ab (if u ∈ W ∩ oldLower P X then b + flag V u else height P q t h X a u)
    (bcount P q X u + flag W u)

theorem height_low (g : u ∈ P.G) (l : X u = some false) :
    height P q t h X a u = ⌈h-((q:ℝ)-a)⌉₊ := by simp [height,rate,g,l]

theorem height_up (bare : h ≤ q+t) (g : u ∈ P.G) (l : X u = some true) :
    height P q t h X a u = 0 := by
  simp only [height,rate,g,l]
  simp [Nat.ceil_eq_zero.mpr (sub_nonpos.mpr bare)]

omit [DecidableEq ι] in
theorem low_iff (g : u ∈ P.G) : u ∈ oldLower P X ↔ X u = some false := by
  simp [oldLower,g]

theorem count_low (g : u ∈ P.G) (l : X u = some false) :
    bcount P q X u = q := by simp [bcount,Jump.b,g,l]

theorem count_up (g : u ∈ P.G) (l : X u = some true) :
    bcount P q X u = q+1 := by simp [bcount,Jump.b,g,l]

theorem granted (g : u ∈ P.G) (l : X u = some false) (iw : u ∈ W) :
    give P q t h X a W V b u = ab (b + flag V u) (q+1) := by
  rw [give,if_neg (by simp [l]),if_pos (Finset.mem_inter.mpr ⟨iw,(low_iff g).mpr l⟩),
    count_low g l,show flag W u = 1 by simp [flag,iw]]

theorem ordinary (o : X u ≠ none) (iw : u ∉ W) :
    give P q t h X a W V b u = ab (height P q t h X a u) (bcount P q X u) := by
  simp [give,iw,o,flag]

theorem upper (bare : h ≤ q+t) (g : u ∈ P.G) (l : X u = some true) (iw : u ∈ W) :
    give P q t h X a W V b u = ab 0 (q+1+1) := by
  have n : u ∉ oldLower P X := by simp [low_iff g,l]
  rw [give,if_neg (by simp [l]),if_neg (fun e => n (Finset.mem_inter.mp e).2),
    count_up g l,height_up bare g l,show flag W u = 1 by simp [flag,iw]]

variable (S : Phase P q h X a W V b β)
include S

theorem caps : b ≤ ⌈h-((q:ℝ)-a)⌉₊ := by
  have t := S.tight
  have l := S.one
  have s := Nat.le_ceil (h-((q:ℝ)-a))
  exact_mod_cast (show (b:ℝ) ≤ ↑⌈h-((q:ℝ)-a)⌉₊ by linarith)

theorem raise_cap (u : ι) :
    h-((q:ℝ)-a)-β ≤ ((b + flag V u : ℕ) : ℝ) ∧
    ((b + flag V u : ℕ) : ℝ) ≤ h-((q:ℝ)-a)-β+1 := by
  by_cases v : u ∈ V
  · simp only [flag,if_pos v,Nat.cast_add,Nat.cast_one]
    have t := S.tie ⟨u,v⟩
    exact ⟨by linarith,by linarith⟩
  · simpa [flag,v] using And.intro S.band S.tight

omit S [Fintype ι] in
theorem donor (u : ι) (p : 0 < b + flag V u) : 0 < b ∨ V.Nonempty := by
  by_cases v : u ∈ V
  · exact Or.inr ⟨u,v⟩
  · left; simpa [flag,v] using p

theorem count (u : ι) :
    give P q t h X a W V b u 0 + flag (W ∩ oldLower P X) u * (⌈h-((q:ℝ)-a)⌉₊-b)
       = height P q t h X a u + flag V u ∧
    give P q t h X a W V b u 1 = bcount P q X u + flag W u ∧
    give P q t h X a W V b u 2 = flag (owners X) u := by
  by_cases k : u ∈ W ∩ oldLower P X
  · obtain ⟨iw,il⟩ := Finset.mem_inter.mp k
    have g := S.sub iw
    have l := (low_iff g).mp il
    rw [granted g l iw,height_low g l,count_low g l,show flag (W ∩ oldLower P X) u = 1 by exact if_pos k]
    simp [flag,iw,l,ab,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd]
    have := caps S
    omega
  have v : u ∉ V := fun e => k (S.raised e)
  rw [show flag (W ∩ oldLower P X) u = 0 by exact if_neg k,show flag V u = 0 by exact if_neg v]
  by_cases c : X u = none
  · simp [give,c,height,bcount,Jump.b,cb,BidFirst.labels.fst,BidFirst.labels.snd,
      BidFirst.labels.thd,flag]
  · rw [give,if_neg c,if_neg k]
    simp [ab,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,flag,c]

omit S in
theorem flags (inc : W ⊆ P.G) : ∑ u ∈ P.G, flag W u = W.card := by
  rw [← sum_flag W]
  exact Finset.sum_subset (Finset.subset_univ _) (fun _ _ ng => if_neg (fun m => ng (inc m)))

theorem stocks :
    (∑ u ∈ P.G, give P q t h X a W V b u 0) +
      (W ∩ oldLower P X).card * (⌈h-((q:ℝ)-a)⌉₊ - b) =
      (∑ u, height P q t h X a u) + V.card ∧
    (∑ u ∈ P.G, give P q t h X a W V b u 1) = Jump.B P.G q X + W.card ∧
    (∑ u ∈ P.G, give P q t h X a W V b u 2) = (P.G ∩ owners X).card := by
  have l : W ∩ oldLower P X ⊆ P.G := fun _ e => S.sub (Finset.mem_inter.mp e).1
  have v : V ⊆ P.G := fun _ e => l (S.raised e)
  refine ⟨?_,?_,?_⟩
  · rw [← flags l,Finset.sum_mul,← Finset.sum_add_distrib]
    simp_rw [fun u => (count S (t:=t) u).1]
    rw [Finset.sum_add_distrib,flags v]
    congr 1
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ f
    simp [height,f]
  · simp_rw [fun u => (count S (t:=t) u).2.1]
    rw [Finset.sum_add_distrib,flags S.sub]
    congr 1
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ f
    simp [bcount,Jump.b,f]
  · simp_rw [fun u => (count S (t:=t) u).2.2]
    simp only [flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 1

end CrossG
end EFX.Board.Selection
