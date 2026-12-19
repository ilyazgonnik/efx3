import EFX.SecondSeed

/-! Exact B capacity at the shifted second crossing. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

open Selection
variable (L : Frame P q t h X i j r a l w b m)

variable {Z V U : Finset ι} {N : ℕ}
include L
theorem start_queue
    (frac : ⌈h⌉₊ = ⌊h⌋₊+1) (T : Roster P q t h X a d Z)
    (sel : Selected P q t h X a b d z)
    (sub : V ⊆ (P.Gᶜ \ Z).erase d) (uv : U ⊆ V) (cap : N ≤ P.s 2) :
    Queue P l (work P Z V d) (shape L z) (guardFloor L (work P Z V d)) N 0
      (serveLow (start L Z V d z) U) := by
  let Y := start L Z V d z
  let W := serveLow Y U
  have eq (k : ι) (ku : k ∈ U) : W k = ab ⌊h⌋₊ 1 := by
    have kv := uv ku
    obtain ⟨ne,c⟩ := Finset.mem_erase.mp (sub kv)
    obtain ⟨ng,nz⟩ := Finset.mem_sdiff.mp c
    have nk := Finset.mem_compl.mp ng
    have pure : Y k = ab ⌊h⌋₊ 0 := by
      simp [Y,start,initial,nz,nk,ne,kv,frac,flag]
    rw [show W k = Y k + single 1 from serve_yes Y ku,pure,ab_step]
  have paid (u : ι) : guardFloor L (work P Z V d) u ≤ bill P u (W u) := by
    apply (start_paid L V frac T sel u).trans
    by_cases e : u ∈ U
    · rw [show W u = Y u + single 1 from serve_yes Y e,plus_b]
      exact le_add_of_nonneg_right (P.rho_pos _).le
    rw [show W u = Y u from serve_no Y e]
  refine ⟨paid,?_,?_,?_⟩
  · intro u v
    change Covered P l u v (bill P u (W u)) (W v)
    apply Covered.mono _ ((higher L _ u).trans (paid u))
    by_cases e : v ∈ U
    · left
      rw [eq v e]
      have m : (⌊h⌋₊ : ℝ) ≤ L.low u := by
        unfold Frame.low
        apply le_add_of_le_of_nonneg _ (L.net_nn u)
        split
        · exact Nat.floor_le (zero_le_one.trans (P.unit.trans L.toEvent.floor))
        exact le_rfl
      have y : (⌊h⌋₊ : ℝ) + P.rho u ≤ L.low u + 1 := by
        by_cases g : u ∈ P.G
        · rw [Frame.low,if_pos g]
          have w : P.rho u - 1 ≤ net P q t h X a u := by
            rw [P.rho_in g]
            exact (L.toEvent.book.protect u).trans (L.first_support.more u)
          linarith only [w,Nat.floor_le (zero_le_one.trans (P.unit.trans L.toEvent.floor))]
        linarith only [m,rhoF g]
      exact ab_safe (fun _ => by simpa using y) (by simpa using add_le_add_right m (P.rho u))
    rw [show W v = Y v from serve_no Y e]
    exact start_safe L V frac T sel u v
  · intro u f
    by_cases e : u ∈ U
    · exact Or.inl (Or.inr ⟨1,le_rfl,eq u e⟩)
    rw [serve_no _ e]
    exact start_shape L frac z f
  · apply cap.trans
    rw [← T.quota,add_zero,← sum_flag]
    apply Finset.sum_le_sum
    intro u _
    by_cases c : u ∈ Z
    · have e : u ∉ U := fun e => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (sub (uv e))).2).2 c
      rw [serve_no _ e]
      simp [bare,start,initial,c,flag]
    simp [flag,c]

theorem second (sel : Selected P q t h X a b d z) (depth : b < z)
    (placed : z < w) (cap : w ≤ z + m + P.s 2) :
    Solvable P.v P.s := by
  have frac := L.full
  have stock := L.S.stock
  have room := L.S.room
  have more := L.S.more
  have budget := L.S.pay
  let W := min m (r - (z+l*P.G.card))
  let N := r - (z+W+l*P.G.card)
  have wp : 0 < W := by unfold W; omega
  have we : N + z + W + l*P.G.card = r := by unfold N W; omega
  have wk : N ≤ P.s 2 := by unfold N W; omega
  obtain ⟨Z,T⟩ := roster_exists L.toEvent a sel.donor
  have fit : m ≤ ((P.Gᶜ \ Z).erase d).card := by
    rw [Finset.card_erase_of_mem T.pos,T.count]
    omega
  obtain ⟨V,_,sub,cm⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) fit
  have wm : W ≤ V.card := by rw [cm]; exact min_le_left _ _
  obtain ⟨U,_,uv,cw⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) wm
  have alive : (work P Z V d).Nonempty := ⟨d,by simp [work,sel.donor]⟩
  have side : ∀ u ∈ work P Z V d, u ∉ P.G :=
    fun _ c => Finset.mem_compl.mp (Finset.mem_inter.mp c).1
  have plan := policy L sel depth alive side (T := N) (by unfold N; omega)
  have Q := start_queue L frac T sel sub uv wk
  obtain ⟨Y,sup,safe⟩ := distribute plan Q
  apply close (Y := Y) (l := l) _ _ _ safe
  · have hq := L.toEvent.book.depth.trans (ceilQ L.toEvent)
    have nle : b+1 ≤ ⌈h⌉₊ := by have := L.room; omega
    have ac := T.aCount ∅ z nle hq sub
    rw [cm] at ac
    rw [sup,serve_count]
    simp [parcel,start]
    omega
  · rw [sup,serve_count,start]
    simp only [Pi.add_apply,T.bCount _ _ _ (Finset.empty_subset _),Finset.card_empty,add_zero]
    rw [L.toEvent.book.stock]
    simp [parcel]
    omega
  · rw [sup,serve_count,start]
    simp [parcel,T.cCount]


theorem Frame.after (no : ¬ Solvable P.v P.s) :
    ∃ z d, z < w ∧ b < z ∧ Selected P q t h X a b d z ∧
      (∀ y, 0 < y → y < z → ¬ reaches P q t h b y) ∧ z+m+P.s 2 < w := by
  obtain ⟨z,d,placed,depth,sel,min⟩ := L.late_bid
  exact ⟨z,d,placed,depth,sel,min,lt_of_not_ge (fun cap => no (second L sel depth placed cap))⟩

theorem Frame.open_count (no : ¬ Solvable P.v P.s) :
    b+1+m+P.s 2 < w := by
  obtain ⟨z,_,_,depth,_,_,left⟩ := L.after no
  omega

end EFX.Board.BidFirst.Shifted

