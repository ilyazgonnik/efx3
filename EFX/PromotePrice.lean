import EFX.PromoteStocks
import EFX.TransferData
import EFX.NoDiscount

/-! Charging a positive discount to two surviving original lower positions.
Only this two-row bound is needed once some promotions have occurred. -/
noncomputable section
namespace EFX.Board
open BidFirst
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e : ℕ} {t h a p α : ℝ} {X : ι → Jump.Pick} {i j d u : ι}

namespace Selection
open Dense
variable {saved bonus : ℕ}

theorem positive_low (bare : h ≤ q+t) (mem : u ∈ positiveG P q t h X a) :
    X u = some false := by
  obtain ⟨g,z⟩ := Finset.mem_filter.mp mem
  cases e : X u with
  | none => simp [height,e] at z
  | some s =>
    cases s
    · rfl
    rw [CrossG.height_up bare g e] at z
    omega

theorem base_max (E : P.Event q t h X i j r) :
    ⌈h-((q:ℝ)-0)⌉₊ + q ≤ ⌈h⌉₊ := by
  apply (Nat.le_sub_iff_add_le (ceilQ E)).mp
  apply Nat.ceil_le.mpr
  rw [Nat.cast_sub (ceilQ E)]
  linarith only [Nat.le_ceil h]

theorem low_cost (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (bare : h ≤ q+t) (two : 2 ≤ (positiveG P q t h X a).card) :
    P.originalCost q t h X + 2*(⌈h-((q:ℝ)-a)⌉₊+q) ≤ BidFirst.cost P q t h X a + 2*⌈h⌉₊ := by
  obtain ⟨V,sub,sz⟩ := Finset.exists_subset_card_eq two
  have e (u : ι) (_ : u ∈ (Finset.univ : Finset ι)) :
      height P q t h X 0 u + flag V u * (⌈h-((q:ℝ)-a)⌉₊+q) ≤
        height P q t h X a u + flag V u * ⌈h⌉₊ := by
    by_cases mem : u ∈ V
    · have g := (Finset.mem_filter.mp (sub mem)).1
      have lo := positive_low bare (sub mem)
      rw [CrossG.height_low g lo,CrossG.height_low g lo,flag,if_pos mem,one_mul,one_mul]
      have := base_max E
      omega
    rw [flag,if_neg mem,zero_mul,zero_mul,add_zero,add_zero]
    unfold height
    split
    · refine Nat.ceil_mono (sub_le_sub_left ?_ _)
      unfold rate
      split
      · exact sub_le_sub_left S.disc _
      exact le_rfl
    exact le_rfl
  have sum := Finset.sum_le_sum e
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,sum_flag,sz] at sum
  rw [← original_cost]
  unfold BidFirst.cost
  omega

theorem AdjustedTransfer.layer_price (T : AdjustedTransfer P q t h X r a saved bonus l w m)
    (M : Mode P q t h X i j r a) (bare : h ≤ q+t)
    (choice : a=0 ∨ P.s 0 < P.originalCost q t h X)
    (bp : 1 ≤ bonus) (rem : bonus < (positiveG P q t h X a).card)
    (gap : (positiveG P q t h X a).card < m+bonus)
    (small : saved < (P.Gᶜ ∩ owners X).card) :
    2*ell q h a+2 ≤ (P.bidD q t h w : ℝ)+m := by
  have lim : 2*(⌈h-((q:ℝ)-a)⌉₊+q)+2 ≤ P.bidD q t h w+m+2*⌈h⌉₊ := by
    rcases choice with z|low
    · rw [z]
      have := base_max M.toEvent
      omega
    have c := low_cost M.toEvent M.support bare (by omega)
    have := T.pay
    omega
  have even : 2*((⌈h-((q:ℝ)-a)⌉₊ : ℝ)+q)+2 ≤
      (P.bidD q t h w:ℝ)+m+2*(⌈h⌉₊:ℝ) := by exact_mod_cast lim
  unfold ell
  linarith only [even]

end Selection
end EFX.Board
