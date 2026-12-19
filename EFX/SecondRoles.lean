import EFX.SecondStopData

/-! Physical positions in the active set. Permutations carry the marker on
the bidder and the complete set of singleton titles to their new owners. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

variable {L : Frame P q t h X i j r a l w b m} {A V C : Finset ι} {Y W : Allocation ι}
variable {M c s N k : ℕ} {e : ι}

structure Positions (A : Finset ι) (M b z n : ℕ) (Y : Allocation ι)
    (d : ι) (V C : Finset ι) : Prop where
  marked : d ∈ A
  lows : V ⊆ A
  titles : C ⊆ A
  omitV : d ∉ V
  omitC : d ∉ C
  disjoint : Disjoint V C
  cover : ∀ u ∈ A, u = d ∨ u ∈ V ∨ u ∈ C
  donor : ∃ y, z ≤ y ∧ y ≤ z+n ∧ Y d = ab (M-b) y
  low : ∀ v ∈ V, ∃ y, 0 < y ∧ y ≤ 1+n ∧ Y v = ab M y
  title : ∀ v ∈ C, Y v = cb 0

namespace Positions
variable (R : Positions A M b z n Y d V C)
include R

theorem change (π : Equiv.Perm ι) (fix : ∀ u ∉ A, π u = u) :
    ∃ d' V' C', Positions A M b z n (Y ∘ π) d' V' C' ∧
      V'.card = V.card ∧ C'.card = C.card := by
  let img (T : Finset ι) := T.map π.symm.toEmbedding
  have inside (u : ι) (c : π u ∈ A) : u ∈ A := by
    by_contra out
    exact out ((fix u out) ▸ c)
  have invert (T : Finset ι) (u : ι) : u ∈ img T ↔ π u ∈ T := by
    simp only [img,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x,hx,rfl⟩; simpa
    intro h
    exact ⟨π u,h,π.symm_apply_apply u⟩
  have dd := π.apply_symm_apply d
  refine ⟨π.symm d,img V,img C,?_,Finset.card_map _,Finset.card_map _⟩
  refine ⟨inside _ (dd.symm ▸ R.marked),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun u e => inside _ (R.lows ((invert _ _).mp e))
  · exact fun u e => inside _ (R.titles ((invert _ _).mp e))
  · exact fun h => R.omitV (dd ▸ (invert _ _).mp h)
  · exact fun h => R.omitC (dd ▸ (invert _ _).mp h)
  · exact Finset.disjoint_left.mpr (fun _ v c => Finset.disjoint_left.mp R.disjoint
      ((invert _ _).mp v) ((invert _ _).mp c))
  · intro u a
    have pa : π u ∈ A := by
      by_contra out
      have eq := π.injective (fix _ out)
      exact out (eq.symm ▸ a)
    rw [invert,invert]
    exact (R.cover _ pa).imp_left (fun h => by rw [← h,π.symm_apply_apply])
  · simpa using R.donor
  · exact fun u m => R.low _ ((invert _ _).mp m)
  · exact fun u m => R.title _ ((invert _ _).mp m)

omit [Fintype ι] in
theorem push (u : ι) (ordinary : u = d ∨ u ∈ V) :
    Positions A M b z (n+1) (give Y 1 u) d V C := by
  refine ⟨R.marked,R.lows,R.titles,R.omitV,R.omitC,R.disjoint,R.cover,?_,?_,?_⟩
  · obtain ⟨y,h1,h2,eq⟩ := R.donor
    by_cases e : d = u
    · exact ⟨y+1,by omega,by omega,by rw [give,if_pos e,eq,ab_step]⟩
    exact ⟨y,h1,by omega,by rw [give,if_neg e,eq]⟩
  · intro v c
    obtain ⟨y,h1,h2,eq⟩ := R.low v c
    by_cases e : v = u
    · exact ⟨y+1,by omega,by omega,by rw [give,if_pos e,eq,ab_step]⟩
    exact ⟨y,h1,by omega,by rw [give,if_neg e,eq]⟩
  · intro v c
    have e : v ≠ u := by
      rintro rfl
      rcases ordinary with e|inV
      · exact R.omitC (e ▸ c)
      exact Finset.disjoint_left.mp R.disjoint inV c
    rw [give,if_neg e,R.title v c]

end Positions

structure Route (L : Frame P q t h X i j r a l w b m) (A : Finset ι)
    (z s c n : ℕ) (Y : Allocation ι) : Prop where
  side : ∀ u ∈ A, u ∉ P.G
  paid : ∀ u, guardFloor L A u ≤ bill P u (Y u)
  safe : ∀ u v, Covered P l u v (bill P u (Y u)) (Y v)
  roles : ∃ d V C, Positions A ⌊h⌋₊ b z n Y d V C ∧ V.card = s ∧ C.card = c

end EFX.Board.BidFirst.Shifted
