import EFX.BonusPatch

noncomputable section
namespace EFX.Board.Bonus
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h p y : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {N W C V Z O : Finset ι} {α S : ι → ℝ}

/-- Local data on the active cohort suffice to construct a full menu. -/
theorem join (H : P.Book q t h X r) (height : (q : ℝ)+1 ≤ h) (hard : h-q < t)
    (active : N = P.G.filter (fun b => h-q < P.R b))
    (cz : Z ⊆ N) (cc : Z.card = (N ∩ owners X).card)
    (sub : V ⊆ N \ Z) (wn : W ⊆ N)
    (price : ∀ j, 0 ≤ α j) (zero : ∀ j ∉ N, α j = 0)
    (own : ∀ i ∈ N, netValue P q h (patched X N Z) V W α i i = S i)
    (bound : ∀ i ∈ N, ∀ j ∈ N, netValue P q h (patched X N Z) V W α i j ≤ S i)
    (low : ∀ i ∈ N, (q : ℝ)*(P.R i - 1) ≤ S i)
    (title : ∀ i ∈ N, P.K i - h ≤ S i)
    (hi : ∀ j ∈ V, ∀ i ∈ N, ((q : ℝ)+1)*P.R i ≤ h + S i) :
    Plan P q h (patched X N Z) V W α (extend P q t h N S) := by
  have vn : V ⊆ N := fun _ v => (Finset.mem_sdiff.mp (sub v)).1
  have g := group active
  have lo (i) : (q : ℝ)*(P.R i-1) ≤ extend P q t h N S i := by
    by_cases a : i ∈ N
    · rw [extend,if_pos a]
      exact low i a
    rw [extend,if_neg a]
    exact P.surplusB q t h i
  have tl (i) : P.K i - h ≤ extend P q t h N S i := by
    by_cases a : i ∈ N
    · rw [extend,if_pos a]
      exact title i a
    rw [extend,if_neg a]
    exact P.surplusC q t h i
  refine ⟨H.depth,height,?_,fun _ w => g (wn w),price,?_,?_,?_,lo,tl,?_⟩
  · intro i v
    have a := vn v
    exact Finset.mem_sdiff.mpr ⟨g a,fun c => (Finset.mem_sdiff.mp (sub v)).2
      ((patch_on a).mp c)⟩
  · rw [patch_count cz cc,← c_count,H.copies]
  · intro i
    by_cases a : i ∈ N
    · rw [extend,if_pos a]
      exact own i a
    rw [extend,if_neg a]
    exact static_own H hard active cz vn wn zero a
  · intro i j
    by_cases a : j ∈ N
    · by_cases b : i ∈ N
      · rw [extend,if_pos b]
        exact bound i b j a
      rw [extend,if_neg b]
      exact inactive_bound height active b (price j)
    rw [static_net cz vn wn zero a]
    split
    · exact tl i
    split
    · exact lo i
    exact (mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr (P.one_R i))).trans (lo i)
  · intro j v i
    by_cases a : i ∈ N
    · rw [extend,if_pos a]
      exact hi j v i a
    linarith only [lo i,inactive height active a]

def rates (P : Board ι) (q : ℕ) (h : ℝ) (i : ι) := P.R i - (h-q)

def complement (P : Board ι) (q : ℕ) (h : ℝ) (i : ι) := rates P q h i - P.shift q h i

def primary (P : Board ι) (q : ℕ) (h p y : ℝ) (i : ι) :=
  (q : ℝ)*(P.R i-1) + Quota.rent (rates P q h) (P.shift q h) p y i

def secondary (P : Board ι) (q : ℕ) (h p y : ℝ) (i : ι) :=
  P.K i-h + Quota.rent (rates P q h) (complement P q h) p y i

theorem primary_net (P : Board ι) (q : ℕ) (h p y : ℝ) (X : ι → Jump.Pick)
    (N Z W : Finset ι) (i j : ι) (a : j ∈ N) (g : j ∈ P.G) :
    netValue P q h (patched X N Z) ∅ W (Quota.charge W Z p y) i j =
      (q : ℝ)*(P.R i-1) + Quota.net (rates P q h) (P.shift q h) W Z p y i j := by
  by_cases c : j ∈ Z <;> by_cases w : j ∈ W <;>
    simp [netValue,count,flag,bill,patch_on a,c,g,w,Quota.net,rates,shift] <;> ring

theorem secondary_net (P : Board ι) (q : ℕ) (h p y : ℝ) (X : ι → Jump.Pick)
    (N O W : Finset ι) (i j : ι) (a : j ∈ N) (g : j ∈ P.G) :
    netValue P q h (patched X N (N \ O)) O W (Quota.charge W O p y) i j =
      P.K i-h + Quota.net (rates P q h) (complement P q h) W O p y i j := by
  by_cases c : j ∈ O <;> by_cases w : j ∈ W <;>
    simp [netValue,count,flag,bill,patch_on a,c,a,g,w,Quota.net,complement,rates,shift] <;> ring

section
omit [Fintype ι] [DecidableEq ι]

theorem rent_floor (R D : ι → ℝ) (p y : ℝ) (i : ι) :
    max 0 (D i) ≤ rent R D p y i := le_add_of_nonneg_right (le_max_left _ _)

theorem rent_zero (R D : ι → ℝ) (p y : ℝ) (i : ι) :
    0 ≤ rent R D p y i := (le_max_left _ _).trans (rent_floor _ _ _ _ _)

theorem rent_delta (R D : ι → ℝ) (p y : ℝ) (i : ι) :
    D i ≤ rent R D p y i := (le_max_right _ _).trans (rent_floor _ _ _ _ _)

theorem rent_gain (R D : ι → ℝ) (p y : ℝ) (i : ι) :
    R i - (p-y) ≤ rent R D p y i := by
  have u : R i - max 0 (D i) + y ≤ bid R D y i := le_max_right _ _
  have v := le_max_right 0 (bid R D y i - p)
  unfold rent
  linarith only [u,v]

end
end EFX.Board.Bonus
