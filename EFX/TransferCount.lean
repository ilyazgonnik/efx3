import EFX.TransferPromoted
import EFX.IntegerCrossG

noncomputable section
namespace EFX.Board.Selection
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r m : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v : ι}

open Dense
namespace Upgrade
variable {T U : Finset ι}

def grant (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (T U : Finset ι) (u : ι) : Bundle :=
  if u ∈ T then ab 0 (q+2) else transfer P q t h X a U u

structure Plan (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (T U : Finset ι) (m : ℕ) : Prop where
  sub : T ⊆ promote P q h X a
  more : T ⊆ U
  src : Released P q t h X a U
  card : U.card = m + T.card

omit [DecidableEq ι] in
theorem winner (sub : T ⊆ promote P q h X a) (uT : u ∈ T) :
    u ∈ P.G ∧ X u = some false ∧ h-((q:ℝ)-a) < P.rho u := by
  obtain ⟨low,hi⟩ := Finset.mem_filter.mp (sub uT)
  exact ⟨(Finset.mem_filter.mp low).1,(Finset.mem_filter.mp low).2,hi⟩

theorem exists_plan (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t)
    (sub : T ⊆ promote P q h X a) (m : ℕ)
    (small : m+T.card ≤ (positiveG P q t h X a).card) :
    ∃ U, Plan P q t h X a T U m := by
  have support : T ⊆ positiveG P q t h X a := by
    intro u e
    obtain ⟨g,l,_⟩ := winner sub e
    refine Finset.mem_filter.mpr ⟨g,?_⟩
    rw [CrossG.height_low g l]
    exact Nat.ceil_pos.mpr (by linarith)
  have same (u : ι) (uG : u ∈ positiveG P q t h X a) :
      (height P q t h X a u : ℝ)+rate q t X a u =
        ↑⌈h-((q:ℝ)-a)⌉₊ + ((q:ℝ)-a) := by
    obtain ⟨g,pos⟩ := Finset.mem_filter.mp uG
    rcases e : X u with _|(_|_)
    · simp [height,e] at pos
    · rw [CrossG.height_low g e,rate,if_pos e]
    · rw [CrossG.height_up bare g e] at pos
      omega
  obtain ⟨U,tu,ug,card⟩ := Finset.exists_subsuperset_card_eq support (by omega) small
  exact ⟨U,sub,tu,⟨⟨ug,fun u um v vm _ => le_of_eq ((same v vm).trans (same u (ug um)).symm)⟩⟩,card⟩

namespace Plan
variable (D : Plan P q t h X a T U m)
include D

theorem counts (u : ι) :
    grant P q t h X a T U u 0 + flag U u + flag T u * ⌈h-((q:ℝ)-a)⌉₊ =
      height P q t h X a u + flag T u ∧
    grant P q t h X a T U u 1 = transfer P q t h X a U u 1 + flag T u ∧
    grant P q t h X a T U u 2 = transfer P q t h X a U u 2 := by
  by_cases tu : u ∈ T
  · obtain ⟨g,l,_⟩ := winner D.sub tu
    simp [grant,tu,ab,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,
      (D.src.counts u).2.1,(D.src.counts u).2.2,flag,D.more tu,CrossG.height_low g l,
      CrossG.count_low g l,l,Nat.add_comm]
    omega
  simpa [grant,tu,show flag T u = 0 from if_neg tu] using (D.src.counts u).1

theorem stocks :
    (∑ u ∈ P.G, grant P q t h X a T U u 0)+m+T.card*⌈h-((q:ℝ)-a)⌉₊ =
      ∑ u, height P q t h X a u ∧
    (∑ u ∈ P.G, grant P q t h X a T U u 1) = Jump.B P.G q X + P.G.card + T.card ∧
    (∑ u ∈ P.G, grant P q t h X a T U u 2) = (P.G ∩ owners X).card := by
  have ug : U ⊆ P.G := fun _ h => (D.src.sub h).1
  have tg : T ⊆ P.G := D.more.trans ug
  have flags {V : Finset ι} (sub : V ⊆ P.G) : (∑ u ∈ P.G, flag V u) = V.card := by
    rw [← sum_flag V]
    exact Finset.sum_subset (Finset.subset_univ _) (fun u _ f => if_neg (fun c => f (sub c)))
  obtain ⟨_,bs,cs⟩ := D.src.stocks
  refine ⟨?_,?_,?_⟩
  · have cnt := Finset.sum_congr (rfl : P.G = P.G) (fun u _ => (D.counts u).1)
    have ht : (∑ u ∈ P.G, height P q t h X a u) = ∑ u, height P q t h X a u :=
      Finset.sum_subset (Finset.subset_univ _) (by intro u _ f; simp [height,f])
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,flags ug,
      flags tg,Finset.sum_add_distrib,flags tg,ht,D.card] at cnt
    omega
  · simp_rw [fun u => (D.counts u).2.1]
    rw [Finset.sum_add_distrib,flags tg,bs]
  · simp_rw [fun u => (D.counts u).2.2]
    exact cs

end Plan
end Upgrade
end EFX.Board.Selection
