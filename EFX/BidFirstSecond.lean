import EFX.BidFirstSeed

/-! Protected observers and all exact stocks at the second crossing. -/
noncomputable section
namespace EFX.Board.BidFirst
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r z : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable (L : P.Ladder q t h X i j r a p d)

variable {Z V U : Finset ι} {m l N : ℕ}

def serveLow (Y : Allocation ι) (U : Finset ι) : Allocation ι :=
  fun u => Y u + parcel (flag U u) 1

omit [Fintype ι] in
theorem serve_yes (Y : Allocation ι) {u : ι} (e : u ∈ U) :
    serveLow Y U u = Y u + single 1 := by
  funext p
  simp [serveLow,flag,e,parcel,single]

omit [Fintype ι] in
theorem serve_no (Y : Allocation ι) {u : ι} (e : u ∉ U) :
    serveLow Y U u = Y u := by
  simp [serveLow,flag,e]

theorem serve_count (Y : Allocation ι) (U : Finset ι) :
    supply (serveLow Y U) = supply Y + parcel U.card 1 := by
  funext u
  by_cases e : (1 : Good) = u <;> simp [serveLow,supply,parcel,e,Finset.sum_add_distrib,sum_flag]

include L
theorem start_queue (late : h - (⌊h⌋₊ : ℝ) < L.omega)
    (frac : ⌈h⌉₊ = ⌊h⌋₊+1) (T : Roster P q t h X a b Z)
    (sel : Selected P q t h X a L.height b z)
    (sub : V ⊆ (P.Gᶜ \ Z).erase b) (uv : U ⊆ V) (cap : N ≤ P.s 2) :
    Queue P (work P Z V b) (shape L z) (guardFloor L (work P Z V b)) N 0
      (serveLow (start L Z V b z) U) := by
  let Y := start L Z V b z
  let W := serveLow Y U
  have eq (k : ι) (ku : k ∈ U) : W k = ab ⌊h⌋₊ 1 := by
    have kv := uv ku
    obtain ⟨ne,c⟩ := Finset.mem_erase.mp (sub kv)
    obtain ⟨ng,nz⟩ := Finset.mem_sdiff.mp c
    have nk := Finset.mem_compl.mp ng
    have pure : Y k = ab ⌊h⌋₊ 0 := by
      simp [Y,start,initial,nz,nk,ne,kv,frac,flag]
    rw [show W k = Y k + single 1 from serve_yes Y ku,pure,ab_step]
  have paid (u : ι) : guardFloor L (work P Z V b) u ≤ bill P u (W u) := by
    apply (start_paid L V late frac T sel u).trans
    by_cases e : u ∈ U
    · rw [show W u = Y u + single 1 from serve_yes Y e,plus_b]
      exact le_add_of_nonneg_right (P.rho_pos _).le
    rw [show W u = Y u from serve_no Y e]
  refine ⟨paid,?_,?_,?_⟩
  · intro u v
    change Safe P u (bill P u (W u)) (W v)
    apply Safe.mono _ ((higher L _ u).trans (paid u))
    by_cases e : v ∈ U
    · rw [eq v e]
      have m : (⌊h⌋₊ : ℝ) ≤ lowerFloor L u := by
        unfold lowerFloor
        apply le_add_of_le_of_nonneg _ (L.net_nn u)
        split
        · exact Nat.floor_le (zero_le_one.trans (P.unit.trans L.floor))
        exact le_rfl
      have y : (⌊h⌋₊ : ℝ) + P.rho u ≤ lowerFloor L u + 1 := by
        by_cases g : u ∈ P.G
        · rw [lowerFloor,if_pos g]
          have w : P.rho u - 1 ≤ L.net u := by
            rw [P.rho_in g]
            exact (L.toEvent.book.protect u).trans (L.first_support.more u)
          linarith only [w,Nat.floor_le (zero_le_one.trans (P.unit.trans L.floor))]
        linarith only [m,rhoF g]
      exact ab_safe (fun _ => by simpa using y) (by simpa using add_le_add_right m (P.rho u))
    rw [show W v = Y v from serve_no Y e]
    exact start_safe L V late frac T sel u v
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

theorem second (late : h - (⌊h⌋₊ : ℝ) < L.omega)
    (frac : ⌈h⌉₊ = ⌊h⌋₊+1)
    (sel : Selected P q t h X a L.height b z) (depth : L.height < z)
    (more : 0 < m) (room : m < L.fset.card)
    (budget : P.s 0 + (L.height+1) + m =
      L.fset.card * ⌈h⌉₊ + L.extras h + l * P.Gᶜ.card)
    (placed : z + 1 + l*P.G.card ≤ r)
    (cap : r ≤ z + m + l*P.G.card + P.s 2) :
    Solvable P.v P.s := by
  let W := min m (r - (z+l*P.G.card))
  let N := r - (z+W+l*P.G.card)
  have wp : 0 < W := by unfold W; omega
  have we : N + z + W + l*P.G.card = r := by unfold N W; omega
  have wk : N ≤ P.s 2 := by unfold N W; omega
  obtain ⟨Z,T⟩ := roster_exists L.toEvent a sel.donor
  have fit : m ≤ ((P.Gᶜ \ Z).erase b).card := by
    rw [Finset.card_erase_of_mem T.pos,T.count]
    unfold Ladder.fset at room
    omega
  obtain ⟨V,_,sub,cm⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) fit
  have wm : W ≤ V.card := by rw [cm]; exact min_le_left _ _
  obtain ⟨U,_,uv,cw⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) wm
  have alive : (work P Z V b).Nonempty := ⟨b,by simp [work,sel.donor]⟩
  have side : ∀ u ∈ work P Z V b, u ∉ P.G :=
    fun _ c => Finset.mem_compl.mp (Finset.mem_inter.mp c).1
  have plan := policy L late sel depth alive side (T := N) (by unfold N; omega)
  have Q := start_queue L late frac T sel sub uv wk
  obtain ⟨Y,sup,safe⟩ := distribute plan Q
  apply close (Y := Y) (l := l) _ _ _ safe
  · have hq := L.toEvent.book.depth.trans (ceilQ L.toEvent)
    have nle : L.height+1 ≤ ⌈h⌉₊ := by have := short_room L late; omega
    have ac := T.aCount ∅ z nle hq sub
    rw [L.first_cost,cm] at ac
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

end EFX.Board.BidFirst
