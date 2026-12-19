import EFX.MarketCover

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)
variable {q : ℕ} {M t h : ℝ} {X : ι → Jump.Pick}

def ceiling (M : ℝ) := 1 ≤ M ∧ ∀ i, P.R i < M

omit [DecidableEq ι] in
theorem ceiling_exists [Nonempty ι] : ∃ M, P.ceiling M := by
  obtain ⟨j,_,H⟩ := Finset.exists_max_image Finset.univ P.R Finset.univ_nonempty
  refine ⟨P.R j+1,by linarith only [P.one_R j],?_⟩
  exact fun i => lt_of_le_of_lt (H i (Finset.mem_univ _)) (by linarith)

omit [DecidableEq ι] in
theorem join_score (hm : P.ceiling M) (q : ℕ) (i : ι) :
    P.score q 1 i = P.score (q+1) M i := by
  rw [P.upper_active i (P.one_R i),P.base_active i (hm.2 i).le]
  unfold baseScore
  push_cast
  ring

def previous (X : ι → Jump.Pick) : ι → Jump.Pick := fun i =>
  if X i = none then none else some (decide (i ∈ P.G))

theorem previous_quota (X : ι → Jump.Pick) : Jump.C (P.previous X) = Jump.C X := by
  have eq : owners (P.previous X) = owners X := by
    ext i
    simp [previous]
  rw [c_count,eq,c_count]

theorem previous_count (hm : P.ceiling M) (ok : ∀ i, P.allowed (q+1) M h i (X i)) :
    Jump.B P.G q (P.previous X) = Jump.B P.G (q+1) X := by
  unfold Jump.B Jump.total
  apply Finset.sum_congr rfl
  intro i _
  have hi := ok i
  cases e : X i with
  | none => simp [previous,e,Jump.b]
  | some z =>
    cases z with
    | false =>
      by_cases g : i ∈ P.G <;> simp [previous,e,Jump.b,g]
    | true =>
      rw [e,allowed] at hi
      exact ((not_le.mpr (hm.2 i)) hi.2.1).elim

theorem previous_quoted (hm : P.ceiling M) (high : P.quoted (q+1) M X) :
    P.quoted q 1 (P.previous X) := by
  obtain ⟨j,hj,hfloor,ok⟩ := high
  refine ⟨j,by simp [previous,hj],by rwa [P.join_score hm],?_⟩
  intro i
  have oi := ok i
  rw [P.join_score hm]
  by_cases eq : X i = none
  · rw [eq,allowed] at oi
    rw [previous,if_pos eq,allowed,P.join_score hm]
    exact oi
  have lose := P.score_loser oi eq
  by_cases g : i ∈ P.G
  · simp only [previous,if_neg eq,decide_eq_true g,allowed,P.join_score hm]
    exact ⟨lose,P.one_R i,g⟩
  · simp only [previous,if_neg eq,decide_eq_false g,allowed,P.join_score hm]
    exact ⟨lose,(P.outside g).le⟩

theorem next_enough (hm : P.ceiling M) (endpt : P.under q 1) :
    P.enough (q+1) M := by
  obtain ⟨W,⟨quota,_,m,_,floor,ok⟩,_⟩ := endpt
  refine ⟨owners W,(c_count W).symm.trans quota,?_⟩
  intro i hi
  have h := ok i
  rw [(mem_owners W i).mp hi,allowed] at h
  rw [← P.join_score hm]
  exact floor.trans h

theorem zero_under (stock : 0 < P.s 1) (hm : P.ceiling M) {Z : Finset ι}
    (hz : P.reserve Z) : P.under 0 M := by
  obtain ⟨X,hx⟩ := P.select hm.1 (P.stage_floor hz P.depth hm.1)
  refine ⟨X,hx,?_⟩
  obtain ⟨_,_,m,_,_,ok⟩ := hx
  have no : uppers X = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have o := ok i
    rw [(mem_uppers X i).mp hi,allowed] at o
    exact (not_le.mpr (hm.2 i)) o.2.1
  rw [b_count ok,no,Finset.card_empty,zero_mul,zero_add]
  exact stock

end EFX.Board
