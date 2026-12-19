import EFX.SecondReceipt

/-! If every remaining lower owner can afford one more B, then giving
one B to each C title funds the additional bare-upper deletions. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

variable {L : Frame P q t h X i j r a l w b m} {A V C : Finset ι} {Y W : Allocation ι}
variable {M c s N k : ℕ} {e : ι}

def returnTo (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (Y : Allocation ι) :=
  fun k => if k ∈ P.G then kept P q t h X a k else Y k

def grants (P : Board ι) (X : ι → Jump.Pick) (C : Finset ι) :=
  (P.G ∩ owners X) ∪ C

namespace Stopped
variable (H : Stopped L z Y d V C)
include H

theorem totalC : (grants P X C).card = P.s 2 := by
  have dis : Disjoint (P.G ∩ owners X) C :=
    Finset.disjoint_left.mpr (fun _ g c => Finset.mem_compl.mp (H.titles c) (Finset.mem_inter.mp g).1)
  rw [grants,Finset.card_union_of_disjoint dis,H.copies,splitC L.toEvent]

theorem disjoint_upper : Disjoint (grants P X C) (uppers X) := by
  apply Finset.disjoint_left.mpr
  intro u t e
  obtain ⟨g,nc⟩ := Finset.mem_sdiff.mp (L.toEvent.book.hit.extra e)
  rcases Finset.mem_union.mp t with p|c
  · exact nc (Finset.mem_inter.mp p).2
  exact Finset.mem_compl.mp (H.titles c) g

theorem is_title (c : u ∈ grants P X C) : returnTo P q t h X a Y u = cb 0 := by
  rcases Finset.mem_union.mp c with p|c
  · obtain ⟨g,e⟩ := Finset.mem_inter.mp p
    rw [returnTo,if_pos g,kept,if_pos ((mem_owners X u).mp e)]
  rw [returnTo,if_neg (Finset.mem_compl.mp (H.titles c)),H.title _ c]

theorem used : z+m ≤ ∑ k ∈ P.Gᶜ, Y k 1 := by
  have s : insert d V ⊆ P.Gᶜ := Finset.insert_subset (Finset.mem_compl.mpr H.side) H.lows
  apply le_trans _ (Finset.sum_le_sum_of_subset s)
  rw [Finset.sum_insert H.omitV]
  apply Nat.add_le_add
  · obtain ⟨y,le,_,e⟩ := H.donor
    rw [e,ab,labels.snd]; exact le
  rw [← H.count,show V.card = ∑ _v ∈ V, (1 : ℕ) by simp]
  apply Finset.sum_le_sum
  intro u a
  obtain ⟨y,pos,_,e⟩ := H.low _ a
  rw [e,ab,labels.snd]
  exact pos

theorem full_F (depth : b < z) (f : u ∉ P.G) (nc : u ∉ C) :
    ((q : ℝ)+1)*P.rho u ≤ bill P u (Y u) := by
  have pure : ((q : ℝ)+1)*P.rho u ≤ (⌊h⌋₊ : ℝ)+1 :=
    (mul_le_of_le_one_right (by positivity) (rhoF f)).trans (add_le_add_right L.floorR 1)
  by_cases eq : u = d
  · subst u
    obtain ⟨y,le,_,e⟩ := H.donor
    rw [e,ab_bill]
    have count : (q : ℝ)+1 ≤ ((⌊h⌋₊-b : ℕ) : ℝ)+y := by
      exact_mod_cast (show q+1 ≤ ⌊h⌋₊-b+y by have := L.floor_ge; omega)
    have p := mul_le_mul_of_nonneg_right count (P.rho_pos d).le
    linarith only [p,mul_le_mul_of_nonneg_left (rhoF f)
      (Nat.cast_nonneg (⌊h⌋₊-b) (α:=ℝ))]
  by_cases lo : u ∈ V
  · obtain ⟨y,pos,_,e⟩ := H.low _ lo
    rw [e,ab_bill]
    have a := le_mul_of_one_le_left (P.rho_pos u).le (show (1 : ℝ) ≤ y by exact_mod_cast pos)
    linarith only [a,L.floorR,mul_le_mul_of_nonneg_left (rhoF f) (Nat.cast_nonneg q (α:=ℝ))]
  rw [(H.other _ f eq lo nc).1,ab_bill,Nat.cast_succ,Nat.cast_zero,zero_mul,add_zero]
  exact pure

theorem payment (depth : b < z) (ready : ∀ u ∈ P.G, X u = some false → P.R u ≤ (⌈h+a-q⌉₊ : ℝ))
    (S : Finset ι) (sub : grants P X C ⊆ S) (u : ι) :
    ((q : ℝ)+1)*P.rho u ≤ bill P u (serveLow (returnTo P q t h X a Y) S u) := by
  have le : bill P u (returnTo P q t h X a Y u) ≤
      bill P u (serveLow (returnTo P q t h X a Y) S u) := by
    by_cases m : u ∈ S
    · rw [serve_yes _ m,plus_b]
      exact le_add_of_nonneg_right (P.rho_pos _).le
    rw [serve_no _ m]
  by_cases c : u ∈ grants P X C
  · rw [serve_yes _ (sub c),H.is_title c,plus_b,cb_bill]
    push_cast
    by_cases g : u ∈ P.G
    · have e := (Finset.mem_inter.mp ((Finset.mem_union.mp c).resolve_right
        (fun h => Finset.mem_compl.mp (H.titles h) g))).2
      have t := netTitle L.toEvent a ((mem_owners X u).mp e)
      have k := L.first_support.floor L.toEvent u
      rw [← P.rho_in g] at k
      linarith only [t,k]
    have m := H.paid _ g
    have y := H.is_title c
    rw [returnTo,if_neg g] at y
    rw [y,cb_bill,Nat.cast_zero,zero_mul,zero_add] at m
    unfold protectedF at m
    have lo := (le_max_left _ _).trans m
    linarith only [lo,L.net_nn u,L.floorR,mul_le_mul_of_nonneg_left (rhoF g) (Nat.cast_nonneg q (α:=ℝ))]
  apply le_trans _ le
  by_cases g : u ∈ P.G
  · rw [returnTo,if_pos g,kept]
    cases e : X u with
    | none => exact (c (by simp [grants,g,e])).elim
    | some x =>
      cases x
      · simp [ab_bill,bcount,Jump.b,height,rate,g,e]
        have o := ready u g e
        rw [← P.rho_in g,show h+a-q = h-((q:ℝ)-a) by ring] at o
        linarith only [o]
      simp [ab_bill,bcount,Jump.b,g,e]
  rw [returnTo,if_neg g]
  exact H.full_F depth g (fun m => c (Finset.mem_union_right _ m))

end Stopped
end EFX.Board.BidFirst.Shifted
