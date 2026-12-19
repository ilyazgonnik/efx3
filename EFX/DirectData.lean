import EFX.IntegerCrossG
import EFX.SecondStopData

noncomputable section
namespace EFX.Board.Selection
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n y : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Z U V : Finset ι}

namespace Direct
def tops (P : Board ι) (q : ℕ) (h : ℝ) (X : ι → Jump.Pick) (a : ℝ) :=
  uppers X ∪ promote P q h X a

def give (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (d : ι) (Z U V : Finset ι) (n y : ℕ) (u : ι) :=
  if u ∈ tops P q h X a then ab 0 (q+1+flag V u)
  else initial P q t h X a d Z U ∅ n y u

theorem promo (e : u ∈ promote P q h X a) :
    u ∈ P.G ∧ X u = some false ∧ h-((q:ℝ)-a) < P.rho u := by
  obtain ⟨l,g⟩ := Finset.mem_filter.mp e
  exact ⟨(Finset.mem_filter.mp l).1,(Finset.mem_filter.mp l).2,g⟩

theorem topG (E : P.Event q t h X i j r) (e : u ∈ tops P q h X a) :
    u ∈ P.G ∧ X u ≠ none := by
  rcases Finset.mem_union.mp e with up|pr
  · have ch := E.choice u
    rw [(mem_uppers _ _).mp up] at ch
    exact ⟨ch.2.2,by simp [(mem_uppers _ _).mp up]⟩
  · obtain ⟨g,l,_⟩ := promo pr
    exact ⟨g,by simp [l]⟩

theorem tops_card (P : Board ι) (q : ℕ) (h a : ℝ) (X : ι → Jump.Pick) :
    (tops P q h X a).card = (uppers X).card + (promote P q h X a).card := by
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro u e p
  have := (mem_uppers _ _).mp e
  simp [(promo p).2.1] at this

theorem tally (E : P.Event q t h X i j r) (A : Roster P q t h X a d Z)
    (bare : h ≤ q+t) (sub : V ⊆ tops P q h X a) (U : Finset ι) (n y : ℕ) (u : ι) :
    let Y := give P q t h X a d Z U V n y
    let I := initial P q t h X a d Z U ∅ n y
    Y u 0 + flag (promote P q h X a) u*⌈h-((q:ℝ)-a)⌉₊ = I u 0 ∧
    Y u 1 = I u 1 + flag (promote P q h X a) u + flag V u ∧ Y u 2 = I u 2 := by
  by_cases e : u ∈ tops P q h X a
  · obtain ⟨g,nc⟩ := topG E e
    have nz : u ∉ Z := fun c => nc ((A.G _ g).mp c)
    by_cases pr : u ∈ promote P q h X a
    · have k := (promo pr).2.1
      simp [give,initial,e,ab,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,
        flag,pr,g,nz,CrossG.height_low g k,CrossG.count_low g k]
    have k := (mem_uppers _ _).mp ((Finset.mem_union.mp e).resolve_right pr)
    simp [give,initial,e,ab,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,
      flag,pr,g,nz,CrossG.height_up bare g k,CrossG.count_up g k]
  have npr : u ∉ promote P q h X a := fun p => e (Finset.mem_union.mpr (.inr p))
  have nv : u ∉ V := fun p => e (sub p)
  simp [give,e,flag,npr,nv]

theorem stocks (E : P.Event q t h X i j r) (A : Roster P q t h X a d Z)
    (bare : h ≤ q+t) (sub : V ⊆ tops P q h X a) (uz : U ⊆ Z)
    (bound : n ≤ ⌈h⌉₊) (y : ℕ) :
    let Y := give P q t h X a d Z U V n y
    supply Y 0 + n + (promote P q h X a).card*⌈h-((q:ℝ)-a)⌉₊ = BidFirst.cost P q t h X a ∧
    supply Y 1 = Jump.B P.G q X + y + U.card + (promote P q h X a).card + V.card ∧
    supply Y 2 = P.s 2 := by
  have cnt := tally E A bare sub U n y
  have eq (f g : ι → ℕ) (h : ∀ u, f u = g u) : ∑ u, f u = ∑ u, g u :=
    Finset.sum_congr rfl (fun u _ => h u)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have s := eq _ _ (fun u => (cnt u).1)
    rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_flag] at s
    have c := A.aCount U y bound (E.book.depth.trans (ceilQ E)) (Finset.empty_subset _)
    rw [Finset.card_empty,add_zero] at c
    unfold supply at c ⊢
    omega
  · have s := eq _ _ (fun u => (cnt u).2.1)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_flag,sum_flag] at s
    rw [← A.bCount n y ∅ uz]; exact s
  · exact (eq _ _ (fun u => (cnt u).2.2)).trans (A.cCount _ _ _ _)

end Direct
end EFX.Board.Selection
