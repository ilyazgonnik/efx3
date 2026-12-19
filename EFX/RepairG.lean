import EFX.SecondStopData

noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

def revised (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (u : ι) :=
  if u ∈ intense P q h a X then ab 0 (q+1) else if X u = none then cb 1
  else ab (height P q t h X a u) (bcount P q X u)

namespace Frame
variable (L : Frame P q t h X i j r a l w b m)

theorem revised_counts (g : u ∈ P.G) :
    revised P q t h X a u 0 + flag (intense P q h a X) u * ⌈h+a-q⌉₊ = height P q t h X a u ∧
    revised P q t h X a u 1 = bcount P q X u + flag (owners X) u + flag (intense P q h a X) u ∧
    revised P q t h X a u 2 = flag (owners X) u := by
  by_cases e : u ∈ intense P q h a X
  · have eq := (Finset.mem_filter.mp e).2.1
    simp [revised,e,ab,labels.fst,labels.snd,labels.thd,flag,eq,bcount,Jump.b,height,rate,g,
      show h-((q:ℝ)-a) = h+a-q by ring]
  by_cases c : X u = none
  · simp [revised,e,cb,labels.fst,labels.snd,labels.thd,flag,c,bcount,Jump.b,height,g]
  simp [revised,e,ab,labels.fst,labels.snd,labels.thd,flag,c]

theorem revised_stocks (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) :
    (∑ k ∈ P.G, revised P q t h X a k 0) + (intense P q h a X).card * ⌈h+a-q⌉₊ =
      ∑ k, height P q t h X a k ∧
    (∑ k ∈ P.G, revised P q t h X a k 1) =
      Jump.B P.G q X + (P.G ∩ owners X).card + (intense P q h a X).card ∧
    (∑ k ∈ P.G, revised P q t h X a k 2) = (P.G ∩ owners X).card := by
  have fp : (∑ k ∈ P.G, flag (intense P q h a X) k) = (intense P q h a X).card := by
    rw [← sum_flag]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ ng
    exact if_neg (fun mem => ng (Finset.mem_filter.mp mem).1)
  have fc : (∑ k ∈ P.G, flag (owners X) k) = (P.G ∩ owners X).card := by
    simp only [flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]; congr 1
  have cnt := fun u (g : u ∈ P.G) => revised_counts (q:=q) (t:=t) (h:=h) (a:=a) (X:=X) g
  refine ⟨?_,?_,?_⟩
  · rw [← fp,Finset.sum_mul,← Finset.sum_add_distrib,
        Finset.sum_congr (rfl : P.G = P.G) (fun u g => (cnt u g).1)]
    exact Finset.sum_subset (Finset.subset_univ _) (by intro u _ f; simp [height,f])
  · rw [Finset.sum_congr (rfl : P.G = P.G) (fun u g => (cnt u g).2.1),
      Finset.sum_add_distrib,Finset.sum_add_distrib,fp,fc]
    have e : (∑ u ∈ P.G, bcount P q X u) = Jump.B P.G q X :=
      Finset.sum_subset (Finset.subset_univ _) (by intro u _ f; simp [bcount,Jump.b,f])
    rw [e]
  · exact (Finset.sum_congr rfl (fun u g => (cnt u g).2.2)).trans fc

include L
theorem revised_own (g : u ∈ P.G) :
    h+net P q t h X a u ≤ bill P u (revised P q t h X a u) := by
  rw [revised]
  split
  next e =>
    obtain ⟨eq,gt⟩ := (Finset.mem_filter.mp e).2
    rw [← P.rho_in g] at gt
    have base := netG L.toEvent a g (show X u ≠ none by simp [eq])
    simp only [bcount,Jump.b,if_pos g,eq,rate,if_true] at base
    rw [ab_bill]
    push_cast; linarith only [gt,base]
  split
  next c =>
    rw [cb_bill,netTitle L.toEvent a c]; push_cast
    linarith only [P.rho_pos u]
  next nc => rw [ab_bill]; exact height_own L.toEvent a g nc

theorem revised_guard (g : u ∈ P.G) (b : v ∈ P.G) :
    Safe P u (bill P u (revised P q t h X a u)) (revised P q t h X a v) := by
  refine Safe.mono ?_ (L.revised_own g)
  rw [revised]
  split
  · apply ab_safe (by simp)
    push_cast
    have floor := L.first_support.floor L.toEvent u
    rw [← P.rho_in g] at floor
    linarith only [floor]
  split
  · exact cb_safe le_rfl (L.first_support.title _) (L.first_support.one L.toEvent _)
  next c => exact ordinary_safe L.toEvent L.first_support u b c

theorem revised_outer (f : u ∉ P.G) (g : v ∈ P.G) :
    Covered P l u v (protectedF P q t h X a u) (revised P q t h X a v) := by
  have le : L.low u ≤ protectedF P q t h X a u := by
    rw [low,if_neg f]; exact le_max_left _ _
  rw [revised]
  split
  · apply Or.inl
    refine Safe.mono ?_ le
    apply ab_safe (by simp)
    rw [low,if_neg f]
    push_cast
    linarith only [L.floorR,L.net_nn u,
      mul_le_mul_of_nonneg_left (rhoF f) (Nat.cast_nonneg q (α:=ℝ))]
  split
  · exact Or.inl (cb_safe le_rfl (le_max_right _ _) ((L.lower_floor_one u).trans le))
  next n => exact (lower_ordinary L u g n).mono le

theorem repairG : ∃ W, RepairG L (intense P q h a X) W := by
  obtain ⟨s0,s1,s2⟩ := revised_stocks P q t h X a
  exact ⟨_,fun _ g => L.revised_own g,fun _ g _ b => L.revised_guard g b,
    fun _ f _ g => L.revised_outer f g,s0,s1,s2⟩

end Frame
end EFX.Board.BidFirst.Shifted
