import EFX.MinimalCentral

/-! Turning intermediate plans into inventory certificates. -/
noncomputable section
namespace EFX.Board.Minimal
open Dense BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r y d M n : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j b u v : ι}
variable {B : ι → ℕ} {C Z V : Finset ι} {π σ : ι → ℝ}

variable {x : ι → ℕ} {U : Finset ι} {m z e : ℕ} {l w : ℝ}

def Reach (P : Board ι) (B : ι → ℕ) (y d k : ℕ) : Prop :=
  ∃ Y, supply Y 0 + d = k ∧ supply Y 1 = (∑ u ∈ P.G, B u) + y ∧ supply Y 2 = P.s 2 ∧
    ∀ u v, Safe P u (BidFirst.bill P u (Y u)) (Y v)

def ord (P : Board ι) (X : ι → Jump.Pick) := (P.Gᶜ \ owners X).card
def tit (P : Board ι) (X : ι → Jump.Pick) := (P.Gᶜ ∩ owners X).card

theorem parts (P : Board ι) (X : ι → Jump.Pick) : ord P X + tit P X = P.Gᶜ.card := split_card _ _

namespace Rise
variable (R : Rise P q t h X i j r a B C π σ y d β)
include R

theorem ordinary_pos : 1 ≤ ord P X := Finset.card_pos.mpr R.toEvent.book.openF

theorem regular (T : Roster P q t h X a b Z) (win : (y : ℝ)*P.rho b = d + β + σ b)
    (W : Ready P h a β π m b Z U V l w x) (uf : U ⊆ P.Gᶜ ∩ Z) (vf : V ⊆ P.Gᶜ \ Z) :
    Reach P B y d (Fcost P X h m + U.card + V.card + ∑ u ∈ P.G, x u) :=
  ⟨_,plan_a T uf vf R.cap B C m y x,plan_b T B C U V m y d x,plan_c R.toActiveMenu T U V m y d x,
    R.regular_safe T win W⟩

theorem small_reach (neg : β < 0) (m : ℕ) (cap : n < ord P X) :
    Reach P B y d (Fcost P X h m + tit P X + n + 1 + amount P.G π (stop h m a β)) := by
  obtain ⟨e,z,b,H⟩ := R.choose_small
  obtain ⟨Z,T⟩ := roster_exists R.toEvent a H.ordinary
  have count : n ≤ ((P.Gᶜ \ Z).erase b).card := by
    rw [Finset.card_erase_of_mem T.pos,T.count]
    unfold ord at cap; omega
  obtain ⟨V,_,sv,cv⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) count
  have out : b ∉ V := fun m => (Finset.mem_erase.mp (sv m)).1 rfl
  have v : V ⊆ P.Gᶜ \ Z := sv.trans (Finset.erase_subset _ _)
  let U := P.Gᶜ ∩ Z
  let x := fun u => ⌈stop h m a β - π u⌉₊
  obtain ⟨Y,eq,safe⟩ := R.central H T neg out (exact_window P.G π (stop h m a β))
  refine ⟨Y,?_,?_,?_,safe⟩
  · have c := plan_a T (Finset.Subset.refl U) v (R.small_cap H) B C m z x
    rw [eq,Pi.add_apply,show parcel (y-z) 1 0 = 0 by simp [parcel],add_zero,← H.depth]
    change supply (plan P B C h m b Z U V z e x) 0 + (e+1) =
      _ + tit P X + n + 1 + ∑ u ∈ P.G, x u
    rw [← add_assoc,c,cv,show U.card = tit P X by exact title_card T]
    omega
  · rw [eq,Pi.add_apply,plan_b T]
    simp [parcel]
    have := H.cap
    omega
  rw [eq,Pi.add_apply,plan_c R.toActiveMenu T]
  simp [parcel]



theorem titles (m : ℕ) (cap : n ≤ tit P X) :
    Reach P B y d (Fcost P X h m + n + amount P.G π (start h m)) := by
  obtain ⟨b,f,win⟩ := R.peak
  obtain ⟨Z,T⟩ := roster_exists R.toEvent a f
  have count : n ≤ (P.Gᶜ ∩ Z).card := by rw [title_card T]; exact cap
  obtain ⟨U,_,su,cu⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) count
  have W : Ready P h a β π m b Z U ∅ (start h m) (start h m)
      (fun u => ⌈start h m - π u⌉₊) :=
    ⟨exact_window _ _ _,le_rfl,le_rfl,le_add_of_nonneg_right zero_le_one,
      Or.inr ⟨le_rfl,rfl⟩, Or.inl (R.gap m).1,by simp,
      fun _ => (R.offset m).1.trans (R.mid_ge m),by simp⟩
  have e := R.regular T win W su (Finset.empty_subset _)
  rw [cu,Finset.card_empty,add_zero] at e
  exact e

theorem before (m : ℕ) (lo : amount P.G π (start h m) ≤ n)
    (hi : n ≤ amount P.G π (stop h m a β)) :
    Reach P B y d (Fcost P X h m + tit P X + n) := by
  obtain ⟨b,f,win⟩ := R.peak
  obtain ⟨Z,T⟩ := roster_exists R.toEvent a f
  obtain ⟨x,I,c⟩ := interpolate (R.pre m) lo hi
  have W : Ready P h a β π m b Z (P.Gᶜ ∩ Z) ∅ (start h m) (stop h m a β) x :=
    ⟨I,le_rfl,R.pre m,(min_le_right _ _).trans (R.post m),
      Or.inl rfl,Or.inl (min_le_left _ _),by simp,fun _ => min_le_right _ _,by simp⟩
  have e := R.regular T win W (Finset.Subset.refl _) (Finset.empty_subset _)
  rw [title_card T,Finset.card_empty,add_zero,c] at e
  exact e

theorem other (m : ℕ) (cap : n < ord P X) (pos : 0 ≤ β) :
    Reach P B y d (Fcost P X h m + tit P X + n + amount P.G π (stop h m a β)) := by
  obtain ⟨b,f,win⟩ := R.peak
  obtain ⟨Z,T⟩ := roster_exists R.toEvent a f
  have count : n ≤ ((P.Gᶜ \ Z).erase b).card := by
    rw [Finset.card_erase_of_mem T.pos,T.count]
    unfold ord at cap; omega
  obtain ⟨V,_,sv,cv⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) count
  have out : b ∉ V := fun p => (Finset.mem_erase.mp (sv p)).1 rfl
  have W : Ready P h a β π m b Z (P.Gᶜ ∩ Z) V (stop h m a β) (stop h m a β)
      (fun u => ⌈stop h m a β - π u⌉₊) :=
    ⟨exact_window _ _ _,R.pre m,le_rfl,(min_le_right _ _).trans (R.post m),
      Or.inl rfl,Or.inl (min_le_left _ _),fun _ => ⟨le_rfl,Or.inl pos⟩,
      fun _ => min_le_right _ _,fun p => (out p).elim⟩
  have e := R.regular T win W (Finset.Subset.refl _) (sv.trans (Finset.erase_subset _ _))
  rw [title_card T,cv] at e
  exact e

theorem between (m : ℕ) (pos : 0 ≤ β) (lo : amount P.G π (stop h m a β) ≤ n)
    (hi : n ≤ amount P.G π (mid h m a β)) :
    Reach P B y d (Fcost P X h m + (P.Gᶜ.card-1) + n) := by
  obtain ⟨b,f,win⟩ := R.peak
  obtain ⟨Z,T⟩ := roster_exists R.toEvent a f
  obtain ⟨x,I,c⟩ := interpolate (min_le_right _ _) lo hi
  have W : Ready P h a β π m b Z (P.Gᶜ ∩ Z) ((P.Gᶜ \ Z).erase b)
      (stop h m a β) (mid h m a β) x :=
    ⟨I,R.pre m,min_le_right _ _,R.post m,Or.inl rfl,Or.inr (Finset.Subset.refl _),
      fun _ => ⟨le_rfl,Or.inl pos⟩,fun _ => le_rfl,by simp⟩
  have e := R.regular T win W (Finset.Subset.refl _) (Finset.erase_subset _ _)
  rw [Finset.card_erase_of_mem T.pos,c,add_assoc (Fcost P X h m) _ (_ - 1),
    show (P.Gᶜ ∩ Z).card + ((P.Gᶜ \ Z).card-1) = P.Gᶜ.card-1
      by have := split_card P.Gᶜ Z; have := Finset.card_pos.mpr ⟨b,T.pos⟩; omega] at e
  exact e

theorem after (m : ℕ) (lo : amount P.G π (mid h m a β) ≤ n)
    (hi : n ≤ amount P.G π (start h m + 1)) :
    Reach P B y d (Fcost P X h m + P.Gᶜ.card + n) := by
  obtain ⟨b,f,win⟩ := R.peak
  obtain ⟨Z,T⟩ := roster_exists R.toEvent a f
  obtain ⟨x,I,c⟩ := interpolate (R.post m) lo hi
  have W : Ready P h a β π m b Z (P.Gᶜ ∩ Z) (P.Gᶜ \ Z)
      (mid h m a β) (start h m + 1) x :=
    ⟨I,(R.offset m).1.trans (R.mid_ge m),R.post m,le_rfl,Or.inl rfl,
      Or.inr (Finset.erase_subset _ _),fun _ => ⟨min_le_right _ _,Or.inr T.pos⟩,
      fun p => (p T.pos).elim,fun _ => ⟨le_rfl,rfl⟩⟩
  have e := R.regular T win W (Finset.Subset.refl _) (Finset.Subset.refl _)
  rw [c,add_assoc (Fcost P X h m) _ (P.Gᶜ \ Z).card,add_comm (P.Gᶜ ∩ Z).card,split_card] at e
  exact e

end Rise
end EFX.Board.Minimal

