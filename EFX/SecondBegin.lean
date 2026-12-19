import EFX.SecondReceipt
import EFX.SecondRoles

/-! Entering the active process with the bidder and every low already
holding a B. At this point all C positions are still singletons. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

variable {A V C : Finset ι} {Y W : Allocation ι}
variable {M c s N k : ℕ} {e : ι}

variable (L : Frame P q t h X i j r a l w b m)
include L

theorem Frame.begin (sel : Selected P q t h X a b d z) :
    ∃ A Y, Route L A z m (P.Gᶜ ∩ owners X).card 0 Y ∧ Receipt L A z 0 Y := by
  obtain ⟨Z,T⟩ := roster_exists L.toEvent a sel.donor
  have fit : m ≤ ((P.Gᶜ \ Z).erase d).card := by
    rw [Finset.card_erase_of_mem T.pos,T.count]
    have := L.S.room; omega
  obtain ⟨V,_,sub,cm⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) fit
  have van (v : ι) (e : v ∈ V) : v ≠ d ∧ v ∉ P.G ∧ v ∉ Z := by
    obtain ⟨nd,c⟩ := Finset.mem_erase.mp (sub e)
    obtain ⟨f,nc⟩ := Finset.mem_sdiff.mp c
    exact ⟨nd,Finset.mem_compl.mp f,nc⟩
  let C := P.Gᶜ ∩ Z
  let A := work P Z V d
  let Y := serveLow (start L Z V d z) V
  have full := L.full
  have Q := start_queue L full T sel sub (Finset.Subset.refl V) (Nat.zero_le _)
  have f (u : ι) (a : u ∈ A) : u ∉ P.G := Finset.mem_compl.mp (Finset.mem_inter.mp a).1
  have card : C.card = (P.Gᶜ ∩ owners X).card := by
    have c := Finset.card_sdiff_add_card_inter P.Gᶜ Z
    have e := Finset.card_sdiff_add_card_inter P.Gᶜ (owners X)
    rw [T.count] at c
    unfold C; omega
  have dv : d ∉ V := fun e => (van _ e).1 rfl
  have dis : Disjoint V C := Finset.disjoint_left.mpr
    (fun u e c => (van _ e).2.2 (Finset.mem_inter.mp c).2)
  refine ⟨A,Y,⟨f,Q.paid,Q.safe,d,V,C,?_,cm,card⟩,?_⟩
  · refine ⟨by simp [A,work,T.outside],?_,?_,dv,
      fun c => T.openD (Finset.mem_inter.mp c).2,dis,?_,?_,?_,?_⟩
    · exact fun u e => by simp [A,work,e,(van _ e).2.1]
    · intro u c
      obtain ⟨ng,z⟩ := Finset.mem_inter.mp c
      simp [A,work,z,Finset.mem_compl.mp ng]
    · intro u act
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp act).2 with eq|m
      · exact Or.inl eq
      exact Or.inr ((Finset.mem_union.mp m).imp_right
        (fun e => Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr (f _ act),e⟩))
    · exact ⟨z,le_rfl,by omega,by
        unfold Y; rw [serve_no _ dv]; simp [start,initial,T.openD,T.outside,full]⟩
    · intro v e
      obtain ⟨ne,ng,nc⟩ := van _ e
      refine ⟨1,by decide,le_rfl,?_⟩
      have eq : start L Z V d z v = ab ⌊h⌋₊ 0 := by
        simp [start,initial,nc,ng,ne,e,full,flag]
      unfold Y; rw [serve_yes _ e,eq,ab_step]
    intro v c
    have nv : v ∉ V := fun e => Finset.disjoint_left.mp dis e c
    unfold Y; rw [serve_no _ nv]
    simp [start,initial,(Finset.mem_inter.mp c).2,flag]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u gu
    have nv : u ∉ V := fun e => (van _ e).2.1 gu
    unfold Y; rw [serve_no _ nv]; simp [start,initial,T.G _ gu,kept,flag,gu]
  · intro u ng na
    have nv : u ∉ V := fun v => na (by simp [A,work,ng,v])
    have nz : u ∉ Z := fun v => na (by simp [A,work,ng,v])
    have nd : u ≠ d := fun v => na (by simp [A,work,T.outside,v])
    refine ⟨?_,T.free u ng nz nd⟩
    unfold Y; rw [serve_no _ nv]; simp [start,initial,ng,nz,nd,nv,flag,full]
  · have hq := L.toEvent.book.depth.trans (ceilQ L.toEvent)
    have nle : b+1 ≤ ⌈h⌉₊ := by have := L.room; omega
    have ac := T.aCount ∅ z nle hq sub
    rw [cm] at ac
    have budget := L.S.pay
    unfold Y; rw [serve_count]; simp [parcel,start]; omega
  · unfold Y; rw [serve_count,start]
    simp only [Pi.add_apply,T.bCount _ _ _ (Finset.empty_subset _),Finset.card_empty,add_zero]
    simp [parcel,cm]
  · unfold Y; rw [serve_count,start]; simp [parcel,T.cCount]

end EFX.Board.BidFirst.Shifted
