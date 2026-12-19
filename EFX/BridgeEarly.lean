import EFX.BridgeData
import EFX.BridgeFloor

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

namespace Low
variable (U : Low P q t h X i j d r z v)
include U

theorem early (e : (P.s 0 : ℝ) + z*v < ((q : ℝ)+1)*v*(F P X).card) :
    Solvable P.v P.s := by
  let N := F P X
  let M := G P X
  let R := (owners X)ᶜ
  have sp : R = N ∪ M := split P _
  have dj : Disjoint N M := separated _ _
  have card : R.card = N.card + M.card := by rw [sp,Finset.card_union_of_disjoint dj]
  have nn : 0 < N.card := U.num
  have rr : 0 < (R.card : ℝ) := by exact_mod_cast (show 0 < R.card by omega)
  let L := ((P.s 0 : ℝ)+P.s 1*v)/R.card
  have total : (P.s 0 : ℝ)+P.s 1*v = R.card*L := by
    unfold L
    rw [mul_div_cancel₀ _ rr.ne']
  rw [U.stockB,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,card,Nat.cast_add] at total
  change (P.s 0 : ℝ)+(((q : ℝ)+1)*M.card+z)*v = _ at total
  change (P.s 0 : ℝ) + z*v < ((q : ℝ)+1)*v*N.card at e
  have up : L < ((q : ℝ)+1)*v := by
    apply lt_of_mul_lt_mul_left _ rr.le
    rw [card,Nat.cast_add]
    linarith only [total,e]
  have alo : (P.s 0 : ℝ) ≤ N.card*L := by
    linarith only [total,mul_nonneg (Nat.cast_nonneg z) U.vpos.le,
      mul_le_mul_of_nonneg_left up.le (Nat.cast_nonneg M.card)]
  have nonneg : 0 ≤ L := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans alo)
    (by exact_mod_cast nn)
  let T := ⌊L⌋₊
  have fl : (T : ℝ) ≤ L := Nat.floor_le nonneg
  have tq : T ≤ q := by
    have b : (T : ℝ) < q+1 := (fl.trans_lt up).trans_le
      (mul_le_of_le_one_right (by positivity) U.vlt.le)
    exact Nat.le_of_lt_succ (by exact_mod_cast b)
  have topA : P.s 0 ≤ (T+1)*N.card := by
    have g := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one L).le (Nat.cast_nonneg N.card)
    rw [Nat.mul_comm]
    exact_mod_cast alo.trans g
  obtain ⟨w,H⟩ := choose_seed U.winnerF
    ((Nat.mul_le_mul_right _ (tq.trans (Nat.le_succ q))).trans U.manyA.le) topA
  let x := fun l => if l ∈ N then w l else 0
  have wn (l : ι) (a : l ∈ N) : x l = w l := if_pos a
  have wm (l : ι) (a : l ∈ M) : x l = 0 :=
    if_neg (fun b => Finset.disjoint_left.mp dj b a)
  have sx : ∑ l ∈ R, x l = P.s 0 := by
    rw [sp,Finset.sum_union dj,Finset.sum_congr (s₁ := N) rfl wn,
      Finset.sum_eq_zero wm,H.amount,add_zero]
  obtain ⟨y,Y⟩ := fill x (P.s 1) (Finset.card_pos.mp
    (show 0 < R.card by omega)) U.vpos
  have price : ((∑ l ∈ R,x l) : ℝ)+P.s 1*v = R.card*L := by
    rw [← Nat.cast_sum,sx]
    unfold L
    rw [mul_div_cancel₀ _ rr.ne']
  have large (l : ι) (a : l ∈ R) : 0 < y l → x l ≤ T :=
    Y.count price rfl U.vpos a
  have hi (l : ι) (a : l ∈ R) : x l ≤ T+1 := by
    rw [sp,Finset.mem_union] at a
    rcases a with b|b
    · rw [wn _ b]; exact H.high _ b
    simp [wm _ b]
  have fair : ∀ l ∈ R, ∀ k ∈ R, Covers v (rate v (x l) (y l)) (x k) (y k) := by
    rcases H.uniform with g|g
    · refine Y.low (Finset.card_pos.mp (show 0 < R.card by omega)) U.vpos hi
        (Or.inl ?_) price rfl U.vlt.le
      intro l a
      rw [sp,Finset.mem_union] at a
      rcases a with b|b
      · rw [wn _ b]; exact g _ b
      simp [wm _ b]
    intro l a k b
    apply by_price U.vlt.le _ (Y.minimum l a k b)
    have tu : (x k : ℝ) - 1 ≤ T := by
      rw [sub_le_iff_le_add]; exact_mod_cast hi k b
    apply tu.trans
    by_contra! bad
    have ym (u : ι) (um : u ∈ M) : y u ≤ q+1 := by
      by_contra! big
      have ge : (q : ℝ)+1 ≤ (y u : ℝ)-1 := by
        rw [le_sub_iff_add_le]
        exact_mod_cast big
      have c := Y.minimum l a u (by rw [sp]; exact Finset.mem_union_right _ um)
        (show 0 < y u by omega)
      rw [wm _ um,rate,Nat.cast_zero] at c
      linarith only [fl,up,bad,c,mul_le_mul_of_nonneg_right ge U.vpos.le]
    have yn (u : ι) (un : u ∈ N) : y u = 0 := by
      by_contra! nz
      have c := Y.minimum l a u (by rw [sp]; exact Finset.mem_union_left _ un)
        (Nat.pos_of_ne_zero nz)
      rw [wn _ un,rate] at c
      linarith only [bad,c,show (T : ℝ) ≤ w u by exact_mod_cast g _ un,
        le_mul_of_one_le_left U.vpos.le (show (1 : ℝ) ≤ y u by exact_mod_cast Nat.pos_of_ne_zero nz)]
    have sum := Y.stock
    rw [sp,Finset.sum_union dj,Finset.sum_eq_zero yn,zero_add,U.stockB] at sum
    have c := Finset.sum_le_sum ym
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm] at c
    have pos := U.left
    change _ = (q+1)*M.card + z at sum
    omega
  refine solve U.quota sx Y.stock ?_
  intro l k b
  have bk : k ∈ R := Finset.mem_compl.mpr b
  unfold wallet
  split
  · rename_i cm
    apply covers_title U.toEvent.book cm
    rcases Nat.eq_zero_or_pos (y k) with zz|p
    · rw [zz,add_zero]
      exact (hi _ bk).trans (Nat.succ_le_succ tq)
    have c := (Y.min_le bk p price.le).trans_lt up
    unfold rate at c
    have lt : (x k : ℝ) + y k < q+1+1 := by
      apply lt_of_mul_lt_mul_right _ U.vpos.le
      linarith only [c,mul_le_of_le_one_right (Nat.cast_nonneg (x k)) U.vlt.le]
    exact Nat.le_of_lt_succ (by exact_mod_cast lt)
  rename_i out
  have a : l ∈ R := Finset.mem_compl.mpr out
  have pay := fair l a k bk
  by_cases ng : l ∈ P.G
  · have g : l ∈ M := Finset.mem_sdiff.mpr ⟨ng,out⟩
    rw [wm _ g] at pay ⊢
    exact transfer_G (U.vlt.le.trans (by rw [P.rho_in ng]; exact P.one_R l))
      U.vpos U.vlt.le pay
  have f : l ∈ N := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr ng,out⟩
  by_cases eq : l = d
  · rwa [eq,U.quote,← eq]
  rw [wn _ f] at pay ⊢
  apply transfer_F (P.rho_pos l).le (U.top _ f) U.vlt.le _
    (fun p => (large k bk p).trans (H.low l f eq)) pay
  rw [sub_le_iff_le_add]
  exact_mod_cast ((hi k bk).trans (Nat.succ_le_succ (H.low l f eq)))

end Low

end EFX.Board.Bridge
