import EFX.BridgeGate

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

omit [Fintype ι] in
theorem balance {A a b : ℕ} (non : N.Nonempty) (lo : a*N.card ≤ A) (hi : A ≤ b*N.card) :
    ∃ x : ι → ℕ, (∑ l ∈ N,x l) = A ∧ (∀ l ∈ N, a ≤ x l ∧ x l ≤ b) ∧
      ∀ l ∈ N, ∀ k ∈ N, x k ≤ x l + 1 := by
  let T := A/N.card
  have nz := Finset.card_pos.mpr non
  have low : a ≤ T := (Nat.le_div_iff_mul_le nz).mpr lo
  have tl : T*N.card ≤ A := Nat.div_mul_le_self _ _
  have th : A < (T+1)*N.card := (Nat.div_lt_iff_lt_mul nz).mp (Nat.lt_succ_self _)
  by_cases eq : T*N.card = A
  · have top := Nat.le_of_mul_le_mul_right (eq.le.trans hi) nz
    exact ⟨fun _ => T,by rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm,eq],
      fun _ _ => ⟨low,top⟩,fun _ _ _ _ => Nat.le_succ _⟩
  have top : T < b := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le
    (lt_of_le_of_ne tl eq) hi)
  rw [Nat.succ_mul] at th
  obtain ⟨D,_,sub,num⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset N)
    (by simp) (show A-T*N.card ≤ N.card by omega)
  let x := fun l => T + flag D l
  have lb (l : ι) : T ≤ x l := Nat.le_add_right _ _
  have ub (l : ι) : x l ≤ T+1 := Nat.add_le_add_left (flag_le _ _) _
  refine ⟨x,?_,fun l _ => ⟨low.trans (lb l),(ub l).trans top⟩,
    fun l _ k _ => (ub k).trans (Nat.succ_le_succ (lb l))⟩
  unfold x
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm,flag_sum sub,num]
  omega

structure Seats (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (j w : ι) (M W : Finset ι) : Prop where
  quota : W.card = P.s 2
  count : M.card = (G P X).card
  roster : Wᶜ = insert w (((F P X).erase j) ∪ M)
  disjoint : Disjoint ((F P X).erase j) M
  single : w ∉ ((F P X).erase j) ∪ M
  covers : ∀ l ∈ W, l ∉ F P X ∧ q + P.surplus q t h l ≤ P.K l ∨ l = j
  upper : ∀ l ∈ M, l ∈ P.G ∧ (q : ℝ)+P.surplus q t h l ≤ ((q : ℝ)+1)*P.rho l

namespace Gate
variable {w : ι} {a b : ℕ} (U : Gate P q t h X i j d r z v w a b)
include U

theorem pivot : j ∈ F P X := by simp [F,U.ordinary,U.outside]

theorem seats : ∃ M W, Seats P q t h X j w M W := by
  have f : w ∉ F P X := U.outsider
  have jp := U.pivot
  have jw : j ≠ w := by rintro rfl; exact f jp
  have jc : j ∉ owners X := (Finset.mem_sdiff.mp jp).2
  have ic : i ∈ owners X := (mem_owners X i).mpr U.winner
  have ji : j ≠ i := by rintro rfl; exact jc ic
  have ig := U.inside
  have jg := U.outside
  have g_not_in : i ∉ G P X := fun m => (Finset.mem_sdiff.mp m).2 ic
  have aux (k : ι) (mk : k ∈ owners X) :
      k ∉ F P X ∧ q + P.surplus q t h k ≤ P.K k :=
    ⟨fun e => (Finset.mem_sdiff.mp e).2 mk,(can_pay U.toEvent.book mk).2⟩
  have out (k : ι) (mk : k ∈ G P X) :
      k ∈ P.G ∧ (q : ℝ)+P.surplus q t h k ≤ ((q : ℝ)+1)*P.rho k := by
    obtain ⟨g,no⟩ := Finset.mem_sdiff.mp mk
    exact ⟨g,floor_pay U.toEvent.book g no⟩
  have ne (k : ι) (mk : k ∈ owners X) :
      (insert j ((owners X).erase k)).card = P.s 2 := by
    have jp' : j ∉ (owners X).erase k := fun m => jc (Finset.mem_erase.mp m).2
    rw [Finset.card_insert_of_notMem jp',Finset.card_erase_of_mem mk,U.toLow.quota]
    exact Nat.sub_add_cancel P.copies
  have cov (k : ι) (l : ι) (ml : l ∈ insert j ((owners X).erase k)) :
      l ∉ F P X ∧ q + P.surplus q t h l ≤ P.K l ∨ l = j := by
    rcases Finset.mem_insert.mp ml with e|e
    · exact Or.inr e
    exact Or.inl (aux _ (Finset.mem_erase.mp e).2)
  by_cases own : w ∈ owners X
  · refine ⟨G P X,_,ne _ own,rfl,?_,(separated P _).mono_left (Finset.erase_subset _ _),
      ?_,cov w,out⟩
    · ext k
      simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_union,Finset.mem_erase,F,G,
        Finset.mem_sdiff]
      by_cases e : k = j
      · subst k; simp [jw,jg]
      by_cases m : k = w
      · subst k; simp [e]
      by_cases g : k ∈ P.G <;> simp [g,e,m]
    simp only [Finset.mem_union,Finset.mem_erase,G,Finset.mem_sdiff]
    exact fun e => e.elim (fun a => f (Finset.mem_sdiff.mpr a.2)) (fun a => a.2 own)
  have wg : w ∈ P.G := by
    by_contra! m; exact f (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr m,own⟩)
  have wi : w ≠ i := by rintro rfl; exact own ic
  have wm : w ∈ G P X := Finset.mem_sdiff.mpr ⟨wg,own⟩
  refine ⟨insert i ((G P X).erase w),_,ne _ ic,?_,?_,?_,?_,cov i,?_⟩
  · rw [Finset.card_insert_of_notMem (fun m => g_not_in (Finset.mem_erase.mp m).2),
      Finset.card_erase_of_mem wm,Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_,wm⟩)]
  · ext k
    simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_union,Finset.mem_erase,F,G,
      Finset.mem_sdiff]
    by_cases e : k = j
    · subst k; simp [jw,jg,ji]
    by_cases m : k = w
    · subst k; simp [e,wi,own]
    by_cases u : k = i
    · subst k; simp [e,m]
    by_cases g : k ∈ P.G <;> simp [g,e,m,u]
  · apply Finset.disjoint_left.mpr
    intro k fm gm
    have a := Finset.mem_compl.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp fm).2).1
    rcases Finset.mem_insert.mp gm with rfl|r
    · exact a ig
    exact a (Finset.mem_sdiff.mp (Finset.mem_erase.mp r).2).1
  · simp [f,wi]
  intro k g
  rcases Finset.mem_insert.mp g with rfl|m
  · refine ⟨ig,?_⟩
    have c := U.choice k
    rw [U.winner] at c
    rw [title_eq c,U.marginal,P.rho_in ig]
    linarith only [U.premium]
  exact out _ (Finset.mem_erase.mp m).2

end Gate

end EFX.Board.Bridge
