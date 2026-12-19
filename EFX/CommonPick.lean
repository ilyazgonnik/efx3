import EFX.CommonMenu
import EFX.TopSet

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {B : ι → ℕ} {C : Finset ι} {π S : ι → ℝ}

/-- A quota of additional B copies at a common threshold. If the old
premium is expensive, pick a threshold below δ whenever possible. -/
theorem bonus_pick (P : Board ι) {δ t : ℝ} {z : ℕ} (small : z ≤ P.G.card)
    (high : 1 ≤ δ) (easy : t ≤ δ ∨ (P.G.filter (fun k => δ < P.R k)).card ≤ z) :
    ∃ (U : Finset ι) (p : ℝ), U.card = z ∧ U ⊆ P.G ∧ 1 ≤ p ∧
      (∀ i ∈ U, p ≤ P.R i) ∧ (∀ i ∉ U, P.R i ≤ p) ∧ (t ≤ δ ∨ p ≤ δ) := by
  let D := P.G.filter (fun k => δ < P.R k)
  obtain ⟨U,card,T,ok⟩ : ∃ U, U.card = z ∧ Quota.Top P.G P.R U ∧ (t ≤ δ ∨ D ⊆ U) := by
    rcases easy with e|e
    · obtain ⟨U,c,T⟩ := Quota.choose _ P.R small
      exact ⟨U,c,T,Or.inl e⟩
    · have top : Quota.Top P.G P.R D := by
        refine ⟨Finset.filter_subset _ _,?_⟩
        intro i m j g o
        have a : P.R j ≤ δ := le_of_not_gt (fun h => o (Finset.mem_filter.mpr ⟨g,h⟩))
        exact a.trans (Finset.mem_filter.mp m).2.le
      obtain ⟨U,s,c,T⟩ := top.extend e small
      exact ⟨U,c,T,Or.inr s⟩
  by_cases ne : (P.G \ U).Nonempty
  · obtain ⟨a,ha,best⟩ := Finset.exists_max_image _ P.R ne
    obtain ⟨ga,na⟩ := Finset.mem_sdiff.mp ha
    refine ⟨U,P.R a,card,T.sub,P.one_R a,fun x u => T.best x u a ga na,?_,?_⟩
    · intro i o
      by_cases g : i ∈ P.G
      · exact best i (Finset.mem_sdiff.mpr ⟨g,o⟩)
      rw [P.outside g]
      exact P.one_R a
    · exact ok.imp_right fun sub =>
        le_of_not_gt (fun h => na (sub (Finset.mem_filter.mpr ⟨ga,h⟩)))
  refine ⟨U,1,card,T.sub,le_rfl,fun x _ => P.one_R x,?_,Or.inr high⟩
  intro i o
  have g : i ∉ P.G := fun m => ne ⟨i,Finset.mem_sdiff.mpr ⟨m,o⟩⟩
  exact (P.outside g).le

def commonBase (P : Board ι) (q : ℕ) (X : ι → Jump.Pick) (i : ι) :=
  q * flag (P.G \ owners X) i + flag (uppers X) i

def commonPrice (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (i : ι) : ℝ :=
  if i ∈ P.Gᶜ \ owners X then 0 else tag q t h X i

def bonusB (P : Board ι) (q : ℕ) (X : ι → Jump.Pick) (U : Finset ι) (i : ι) :=
  P.commonBase q X i + flag U i
def bonusTag (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (U : Finset ι) (p : ℝ) (i : ι) :=
  P.commonPrice q t h X i + (flag U i : ℝ)*p
def bonusNet (P : Board ι) (q : ℕ) (t h p : ℝ) (i : ι) :=
  P.surplus q t h i + max 0 (P.R i - p)

end EFX.Board
