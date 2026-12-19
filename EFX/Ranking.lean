import EFX.Offers
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

noncomputable section
namespace EFX.Board

variable {ι : Type} [Fintype ι] (P : Board ι)
variable {q : ℕ} {t h : ℝ} {X : ι → Jump.Pick}

def preferF (q : ℕ) (X : ι → Jump.Pick) :=
  ∀ i, X i = none → i ∈ P.G → ∀ j, X j ≠ none → j ∉ P.G → P.K j < P.baseScore q i

def quoted (q : ℕ) (t : ℝ) (X : ι → Jump.Pick) :=
  ∃ i, X i = none ∧ (P.d : ℝ) ≤ P.score q t i ∧
    ∀ j, P.allowed q t (P.score q t i) j (X j)

def ranked (q : ℕ) (t : ℝ) (X : ι → Jump.Pick) :=
  Jump.C X = P.s 2 ∧ P.preferF q X ∧ P.quoted q t X

/-- Every choice of the required quota contains a row at or below the floor. -/
def stop (q : ℕ) (t : ℝ) :=
  ∀ Z : Finset ι, Z.card = P.s 2 → ∃ i, i ∈ Z ∧ P.score q t i ≤ P.d

def enough (q : ℕ) (t : ℝ) :=
  ∃ Z : Finset ι, Z.card = P.s 2 ∧ ∀ i ∈ Z, (P.d : ℝ) ≤ P.score q t i

theorem enough_of_no_stop (ns : ¬ P.stop q t) : P.enough q t := by
  unfold stop at ns
  push_neg at ns
  obtain ⟨Z,c,b⟩ := ns
  exact ⟨Z,c,fun i hi => (b i hi).le⟩

theorem score_out {i : ι} (notG : i ∉ P.G) (u : 1 ≤ t) :
    P.score q t i = P.K i := by
  have r := P.outside notG
  unfold score baseScore
  rw [r,sub_self,mul_zero,sub_zero,min_eq_left (by linarith)]

theorem score_le_base (i : ι) : P.score q t i ≤ P.baseScore q i := min_le_left _ _

theorem base_active (i : ι) (hle : P.R i ≤ t) :
    P.score q t i = P.baseScore q i := min_eq_left (by linarith)

theorem upper_active (i : ι) (hle : t ≤ P.R i) :
    P.score q t i = P.baseScore q i - P.R i + t := min_eq_right (by linarith)

theorem best (w : ι → ℝ) (D : Finset ι) (ne : D.Nonempty) :
    ∃ i ∈ D, ∀ j ∈ D, w j ≤ w i ∧ (i ∈ P.G → j ∉ P.G → w j < w i) := by
  classical
  obtain ⟨i,hi,H⟩ := Finset.exists_max_image D w ne
  by_cases alt : ∃ j ∈ D, j ∉ P.G ∧ w j = w i
  · obtain ⟨j,hj,out,e⟩ := alt
    exact ⟨j,hj,fun k hk => ⟨(H k hk).trans e.ge,fun g => (out g).elim⟩⟩
  · refine ⟨i,hi,fun j hj => ⟨H j hj,fun _ ng => ?_⟩⟩
    exact lt_of_le_of_ne (H j hj) (fun e => alt ⟨j,hj,ng,e⟩)

theorem choose (w : ι → ℝ) (n : ℕ) (hn : n ≤ Fintype.card ι) :
    ∃ Z : Finset ι, Z.card = n ∧ ∀ i ∈ Z, ∀ j ∉ Z,
      w j ≤ w i ∧ (i ∈ P.G → j ∉ P.G → w j < w i) := by
  classical
  induction n with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨Z,card,top⟩ := ih (by omega)
    have ne : Zᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro e
      have m := Finset.card_add_card_compl Z
      rw [e,Finset.card_empty] at m
      omega
    obtain ⟨i,hi,ord⟩ := P.best w Zᶜ ne
    refine ⟨insert i Z,by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi),card],?_⟩
    intro j hj k hk
    have ko : k ∉ Z := fun mem => hk (Finset.mem_insert_of_mem mem)
    rcases Finset.mem_insert.mp hj with rfl | mem
    · exact ord k (Finset.mem_compl.mpr ko)
    · exact top j mem k ko

theorem select (u : 1 ≤ t) (av : P.enough q t) :
    ∃ X, P.ranked q t X := by
  classical
  obtain ⟨Z,card,top⟩ := P.choose (P.score q t) (P.s 2) P.small.le
  obtain ⟨D,dc,ds⟩ := av
  have ne : Z.Nonempty := Finset.card_pos.mp (card.symm ▸ P.copies)
  obtain ⟨m,hm,low⟩ := Finset.exists_min_image Z (P.score q t) ne
  have floor : (P.d : ℝ) ≤ P.score q t m := by
    by_cases mm : m ∈ D
    · exact ds _ mm
    have hsub : ¬ D ⊆ Z := by
      intro sub
      have eq := Finset.eq_of_subset_of_card_le sub (card.trans dc.symm).le
      exact mm (eq.symm ▸ hm)
    obtain ⟨j,hj,nj⟩ := Finset.not_subset.mp hsub
    exact (ds _ hj).trans (top m hm j nj).1
  let W : ι → Jump.Pick := fun i =>
    if i ∈ Z then none else some (decide (t < P.R i))
  have winI (i : ι) : W i = none ↔ i ∈ Z := by simp [W]
  have set : owners W = Z := by ext i; rw [mem_owners,winI]
  refine ⟨W,by rw [c_count,set,card],?_,m,(winI m).mpr hm,floor,?_⟩
  · intro i hi ig j hj jg
    have h := (top i ((winI i).mp hi) j (fun z => hj ((winI j).mpr z))).2 ig jg
    rw [P.score_out jg u] at h
    exact h.trans_le (P.score_le_base i)
  · intro j
    by_cases hz : j ∈ Z
    · rw [(winI j).mpr hz,allowed]
      exact low j hz
    have h := (top m hm j hz).1
    by_cases hb : t < P.R j
    · have g : j ∈ P.G := by
        by_contra ng
        rw [P.outside ng] at hb
        exact (not_lt.mpr u) hb
      simpa only [W,if_neg hz,decide_eq_true hb,allowed] using
        (show P.score q t j ≤ P.score q t m ∧ t ≤ P.R j ∧ j ∈ P.G from ⟨h,hb.le,g⟩)
    · simpa only [W,if_neg hz,decide_eq_false hb,allowed] using
        (show P.score q t j ≤ P.score q t m ∧ P.R j ≤ t from ⟨h,le_of_not_gt hb⟩)

theorem score_loser {i : ι} (ok : P.allowed q t h i (X i)) (hn : X i ≠ none) :
    P.score q t i ≤ h := by
  cases e : X i with
  | none => exact (hn e).elim
  | some z => cases z <;> rw [e,allowed] at ok <;> exact ok.1

theorem price_le {Y : ι → Jump.Pick} {i j : ι}
    (hx : Jump.C X = P.s 2) (hy : Jump.C Y = P.s 2)
    (_xi : X i = none) (yj : Y j = none)
    (ox : ∀ p, P.allowed q t (P.score q t i) p (X p))
    (oy : ∀ p, P.allowed q t (P.score q t j) p (Y p)) :
    P.score q t i ≤ P.score q t j := by
  by_cases xj : X j = none
  · have o := ox j
    rwa [xj,allowed] at o
  have missing : ¬ owners X ⊆ owners Y := by
    intro sub
    have e := Finset.eq_of_subset_of_card_le sub (by rw [← c_count,← c_count,hx,hy])
    exact xj ((mem_owners X j).mp (e.symm ▸ (mem_owners Y j).mpr yj))
  obtain ⟨l,li,lo⟩ := Finset.not_subset.mp missing
  have w := ox l
  rw [(mem_owners X l).mp li,allowed] at w
  exact w.trans (P.score_loser (oy l) (fun e => lo ((mem_owners Y l).mpr e)))

end EFX.Board
