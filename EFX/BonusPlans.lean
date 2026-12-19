import EFX.BonusJoin

/-! Realization of either quota solution at the physical C price. -/
noncomputable section
namespace EFX.Board.Bonus
open Dense Quota
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n z : ℕ} {t h p y : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {N W C V Z O : Finset ι} {α S : ι → ℝ}

theorem primary_plan (H : P.Book q t h X r) (height : (q : ℝ)+1 ≤ h) (hard : h-q < t)
    (active : N = P.G.filter (fun b => h-q < P.R b))
    (quota : Quota.Priced N (rates P q h) (P.shift q h) W C p y)
    (wc : W.card = (uppers X).card + z) (cc : C.card = (N ∩ owners X).card)
    (py : y ≤ p) (many : (uppers X).card ≤ (W \ C).card) :
    ∃ C V W α S, Plan P q h C V W α S ∧ P.Gᶜ \ C = P.Gᶜ \ owners X ∧
      (uppers X).card ≤ ((P.G \ C) ∩ (V ∪ W)).card ∧ V.card + W.card = (uppers X).card + z ∧
      (p-y ≤ t-(h-q) → ∀ i, ((q : ℝ)+1)*P.R i ≤ q+t+S i) := by
  have g := group active
  have cz := quota.accept.sub
  refine ⟨patched X N C,∅,W,Quota.charge W C p y,extend P q t h N (primary P q h p y),
    ?_,patch_out cz g,?_,by simpa using wc,?_⟩
  · refine join H height hard active cz cc (Finset.empty_subset _) quota.inside
      (extra_nonneg _ _ quota.sign py) ?_ ?_ ?_ ?_ ?_ ?_
    · intro j a
      rw [Quota.charge,if_neg (fun w => a (quota.inside w))]
    · intro i a
      rw [primary_net _ _ _ _ _ _ _ _ _ _ _ a (g a),quota.own a]
      rfl
    · intro i _ j a
      rw [primary_net _ _ _ _ _ _ _ _ _ _ _ a (g a)]
      exact add_le_add le_rfl (net_le _ _ _ _ _ _ _ _)
    · intro i _
      exact le_add_of_nonneg_right (rent_zero _ _ _ _ _)
    · intro i _
      have u := rent_delta (rates P q h) (P.shift q h) p y i
      unfold shift at u
      unfold primary shift
      linarith only [u]
    · simp
  · apply many.trans
    apply Finset.card_le_card
    intro i a
    obtain ⟨w,c⟩ := Finset.mem_sdiff.mp a
    have b := quota.inside w
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨g b,fun s => c ((patch_on b).mp s)⟩,
      Finset.mem_union_right _ w⟩
  · intro small i
    by_cases a : i ∈ N
    · have u := rent_gain (rates P q h) (P.shift q h) p y i
      rw [extend,if_pos a,primary]
      unfold rates at u ⊢
      linarith only [u,small]
    rw [extend,if_neg a]
    linarith only [P.surplusU q t h i]

theorem secondary_plan (H : P.Book q t h X r) (height : (q : ℝ)+1 ≤ h) (hard : h-q < t)
    (active : N = P.G.filter (fun b => h-q < P.R b))
    (quota : Quota.Priced N (rates P q h) (complement P q h) W O p y)
    (wc : W.card + (N \ (N ∩ owners X)).card = (uppers X).card + z)
    (cc : O.card = (N \ (N ∩ owners X)).card) (py : y ≤ p) :
    ∃ C V W α S, Plan P q h C V W α S ∧ P.Gᶜ \ C = P.Gᶜ \ owners X ∧
      (uppers X).card ≤ ((P.G \ C) ∩ (V ∪ W)).card ∧ V.card + W.card = (uppers X).card + z ∧
      (∀ i, ((q : ℝ)+1)*P.R i ≤ q+t+S i) := by
  have g := group active
  have cz := quota.accept.sub
  have nc : (N \ O).card = (N ∩ owners X).card := by
    rw [Finset.card_sdiff_of_subset cz,cc]
    have a : N ∩ owners X ⊆ N := Finset.inter_subset_left
    rw [Finset.card_sdiff_of_subset a]
    have := Finset.card_le_card a
    omega
  have sub : O ⊆ N \ (N \ O) := by
    intro i m
    exact Finset.mem_sdiff.mpr ⟨cz m,fun w => (Finset.mem_sdiff.mp w).2 m⟩
  have hi (i : ι) : ((q : ℝ)+1)*P.R i ≤ h + secondary P q h p y i := by
    have u := rent_delta (rates P q h) (complement P q h) p y i
    unfold secondary
    unfold complement rates shift at u ⊢
    linarith only [u]
  refine ⟨patched X N (N \ O),O,W,Quota.charge W O p y,extend P q t h N (secondary P q h p y),
    ?_,patch_out Finset.sdiff_subset g,?_,by omega,?_⟩
  · refine join H height hard active Finset.sdiff_subset nc sub quota.inside
      (extra_nonneg _ _ quota.sign py) ?_ ?_ ?_ ?_ ?_ ?_
    · intro j a
      rw [Quota.charge,if_neg (fun w => a (quota.inside w))]
    · intro i a
      rw [secondary_net _ _ _ _ _ _ _ _ _ _ _ a (g a),quota.own a]
      rfl
    · intro i _ j a
      rw [secondary_net _ _ _ _ _ _ _ _ _ _ _ a (g a)]
      exact add_le_add le_rfl (net_le _ _ _ _ _ _ _ _)
    · intro i a
      rw [active] at a
      linarith only [hi i,(Finset.mem_filter.mp a).2]
    · intro i _
      exact le_add_of_nonneg_right (rent_zero _ _ _ _ _)
    · exact fun _ _ i _ => hi i
  · have a := Finset.card_le_card (upper_active H hard active)
    rw [← cc] at a
    apply a.trans
    apply Finset.card_le_card
    intro i m
    have b := cz m
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨g b,fun s =>
      (Finset.mem_sdiff.mp (sub m)).2 ((patch_on b).mp s)⟩,Finset.mem_union_left _ m⟩
  · intro i
    by_cases a : i ∈ N
    · rw [extend,if_pos a]
      linarith only [hi i,hard]
    rw [extend,if_neg a]
    linarith only [P.surplusU q t h i]

end EFX.Board.Bonus
