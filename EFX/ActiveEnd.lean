import EFX.ActiveFill
import EFX.ActiveReturn

/-! A translated G menu can be used alone as a complete solution whenever
the available A supply covers the local costs and the set-aside layers. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z n l : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Active.Account
open Dense
variable {B : ι → ℕ} {C : Finset ι} {π S : ι → ℝ} {u k : ι}


variable (T : Account P q t h X a z B C π S)
    (E : P.Event q t h X i j r) (D : Support P q t h X a)
include T E D

theorem solvable (split : r = z + l*P.G.card) (room : P.activeCost h X π + l*P.Gᶜ.card ≤ P.s 0) :
    Solvable P.v P.s := by
  letI : Nonempty ι := ⟨i⟩
  let B' (k : ι) := if k ∈ P.G then B k else 0
  let C' := C ∪ (owners X \ P.G)
  let π' (k : ι) := if k ∈ P.G then π k else if k ∈ owners X then h else 0
  have Gin (k : ι) (g : k ∈ P.G) :
      activeBase B' C' k = activeBase B C k := by simp [activeBase,B',C',g]
  have Fin (k : ι) (f : k ∉ P.G) :
      activeBase B' C' k = if k ∈ owners X then cb 0 else ab 0 0 := by
    have nc : k ∉ C := fun c => f (T.menu.sub c)
    simp [activeBase,B',C',f,nc]
  have title (u : ι) : P.K u ≤ h + S u :=
    (D.title u).trans (add_le_add_left (T.menu.more u) _)
  have sn (u : ι) : 0 ≤ S u := (D.nn u).trans (T.menu.more u)
  have one (u : ι) : P.R u ≤ h + S u :=
    (D.one E u).trans (add_le_add_left (T.menu.more u) _)
  apply Active.fill (P := P) (l:=l) (B:=B') (C:=C') (π:=π') (S:=S) (h:=h)
  · intro k
    by_cases g : k ∈ P.G
    · unfold π'; rw [Gin k g,if_pos g]; exact T.menu.own k g
    have ff := T.menu.outside k g
    unfold π'; rw [Fin k g,if_neg g,ff,← netF q t h X a g]
    by_cases c : k ∈ owners X
    · rw [if_pos c,if_pos c,cb_bill,Nat.cast_zero,zero_mul,zero_add]
      exact (netTitle E a ((mem_owners X k).mp c)).symm
    rw [if_neg c,if_neg c,ab_bill,netOrd E a g (fun e => c ((mem_owners X k).mpr e))]
    simp
  · intro u k
    by_cases g : k ∈ P.G
    · rw [Gin k g]; exact T.menu.bare u k g
    rw [Fin k g]
    split
    · exact cb_safe (by decide) (title u) (one u)
    exact a_safe (by rw [Nat.cast_zero]; linarith only [P.one_R u,one u])
  · intro u k x
    by_cases g : k ∈ P.G
    · unfold π'; rw [Gin k g,if_pos g]; exact T.menu.step u k g x
    unfold π'; rw [Fin k g,if_neg g]
    by_cases c : k ∈ owners X
    · rw [if_pos c,if_pos c]
      have m := title u
      have y := one u
      simp [Safe,BidFirst.bill,cb,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,parcel]
      refine ⟨by linarith only [P.one_R u,m],?_⟩
      intro p hp
      rcases BidFirst.labels.cover p with rfl|rfl|rfl
      · simp [row]; linarith only [m]
      · simp [BidFirst.labels.snd] at hp
      · simp [row]; linarith only [P.one_R u,y]
    rw [if_neg c,if_neg c]
    have eq : ab 0 0 + parcel (x+1) 0 = ab (x+1) 0 := by simp [ab,triple]
    rw [eq]
    apply a_safe
    rw [Nat.cast_succ]; linarith only [sn u]
  · have count : (∑ k, ⌈h - π' k⌉₊) = P.activeCost h X π := by
      have e (k : ι) : ⌈h - π' k⌉₊ =
          flag (P.Gᶜ \ owners X) k * ⌈h⌉₊ + if k ∈ P.G then ⌈h - π k⌉₊ else 0 := by
        by_cases g : k ∈ P.G
        · simp [π',flag,g]
        by_cases c : X k = none <;> simp [π',flag,g,c]
      simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,sum_flag,← Finset.sum_filter]
      have s : Finset.univ.filter (fun k => k ∈ P.G) = P.G := by ext; simp
      rw [s]; rfl
    rwa [count]
  · have e : (∑ k, B' k) = ∑ k ∈ P.G, B k := by
      unfold B'
      rw [← Finset.sum_filter]
      have s : Finset.univ.filter (fun k => k ∈ P.G) = P.G := by ext; simp
      rw [s]
    rw [e,T.sum,E.book.stock,split,Nat.add_assoc]
  · have dis : Disjoint C (owners X \ P.G) :=
      Finset.disjoint_left.mpr (fun _ c m => (Finset.mem_sdiff.mp m).2 (T.menu.sub c))
    rw [Finset.card_union_of_disjoint dis,T.menu.copies,Finset.inter_comm,add_comm,
      Finset.card_sdiff_add_card_inter,← c_count,E.copies]

end Active.Account
end EFX.Board
