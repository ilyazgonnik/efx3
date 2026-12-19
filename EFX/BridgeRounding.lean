import EFX.BridgeFloor

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

variable {s T A : ℕ} {L : ℝ}

theorem round_new (vp : 0 < v) (s0 : 0 < s) (le : (T : ℝ) < (q : ℝ)*v)
    (many : (q+1)*(s-1) < A) (late : ((q : ℝ)+1)*v*s ≤ A+z*v)
    (tot : (A : ℝ) + z*v = s*L) (tq : T < q) (Lhi : L < (T : ℝ)+1)
    (Ahi : T*s < A) : (q : ℝ)*v < T+v ∧ (T+1)*s ≤ A+z := by
  have r0 : 0 < (s : ℝ) := by exact_mod_cast s0
  have bound : (q : ℝ)*v + v < T+1 := by
    apply lt_of_mul_lt_mul_right _ r0.le
    linarith only [late,tot,mul_lt_mul_of_pos_left Lhi r0]
  constructor
  · have s1 : 2 ≤ s := by
      by_contra! lo
      have e : s = 1 := by omega
      rw [e,Nat.mul_one] at Ahi
      rw [e,Nat.cast_one,one_mul] at tot
      linarith only [Lhi,tot,mul_nonneg (Nat.cast_nonneg z) vp.le,
        show (T : ℝ)+1 ≤ A by exact_mod_cast Ahi]
    have g : (q : ℝ) < (T : ℝ)+(T : ℝ)+1 := by
      apply lt_of_mul_lt_mul_right _ r0.le
      have d : ((q : ℝ)+1)*(s-1) < A := by
        have k : (↑((q+1)*(s-1)) : ℝ) < A := by exact_mod_cast many
        rwa [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub s0,Nat.cast_one] at k
      have c : (2 : ℝ) ≤ s := by exact_mod_cast s1
      linarith only [mul_nonneg (sub_nonneg.mpr c) (show 0 ≤ (q : ℝ)+1 by positivity),
        d,tot,mul_lt_mul_of_pos_left Lhi r0,mul_nonneg (Nat.cast_nonneg z) vp.le]
    have k : q ≤ T + T := Nat.le_of_lt_succ (by exact_mod_cast g)
    have half : (1 : ℝ) < 2*v := by
      apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg q)
      linarith only [le,show (q : ℝ) ≤ T + (T : ℝ) by exact_mod_cast k]
    linarith only [half,bound]
  by_contra! small
  have a : ((q : ℝ)+1)*(s-1) < A := by
    have k : (↑((q+1)*(s-1)) : ℝ) < A := by exact_mod_cast many
    rwa [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub s0,Nat.cast_one] at k
  have k : (A : ℝ)+z+1 ≤ ((T : ℝ)+1)*s := by exact_mod_cast small
  have sz : (z : ℝ) < s := by
    linarith only [k,show (T : ℝ)*s < A by exact_mod_cast Ahi]
  have eq := mul_lt_mul_of_pos_right le (show 0 < ((q : ℝ)+1)*s-z by
    linarith only [sz,mul_nonneg (Nat.cast_nonneg q (α := ℝ)) r0.le])
  have g := mul_le_mul_of_nonneg_right k (Nat.cast_nonneg q)
  have d := mul_le_mul_of_nonneg_right late (Nat.cast_nonneg q)
  have e := mul_nonneg (sub_nonneg.mpr (show (T : ℝ) ≤ q by exact_mod_cast tq.le))
    (Nat.cast_nonneg z)
  linarith only [eq,g,d,a,k,e,Nat.cast_nonneg z (α := ℝ)]

omit [Fintype ι] [DecidableEq ι] in
theorem Fill.promote (H : Fill v N x y z) (m : i ∈ N) (vp : 0 < v)
    (many : (q+1)*(N.card-1) < A)
    (late : ((q : ℝ)+1)*v*N.card ≤ A+z*v)
    (tot : (A : ℝ) + z*v = N.card*L) (tq : T < q) (Lhi : L < (T : ℝ)+1)
    (ht : (T : ℝ) ≤ L) (sum : ∑ l ∈ N,x l = A) (hi : ∀ l ∈ N, x l ≤ T+1)
    (uni : (∀ l ∈ N, x l ≤ T) ∨ ∀ l ∈ N, T ≤ x l) :
    (q : ℝ)*v ≤ rate v (x i) (y i) := by
  have sn : 0 < N.card := Finset.card_pos.mpr ⟨i,m⟩
  have card : 0 < (N.card : ℝ) := by exact_mod_cast sn
  have room : (q : ℝ)*v + v ≤ L := by
    apply le_of_mul_le_mul_left _ card
    linarith only [tot,late]
  by_cases k : ∀ l ∈ N, x l ≤ T
  · have fl := ht
    refine H.reach (L := L)
      (fun j jm => le_trans (by exact_mod_cast k _ jm : (x j : ℝ) ≤ T) fl) ?_ room vp m
    rw [← Nat.cast_sum,sum,tot]
  have g := uni.resolve_left k
  have strict : T*N.card < A := by
    push Not at k
    rw [← sum,Nat.mul_comm,← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_lt_sum g k
  by_contra! bad
  have xi : (T : ℝ) ≤ x i := by exact_mod_cast g _ m
  unfold rate at bad
  have b : (T : ℝ) < q*v := by
    linarith only [xi,bad,mul_nonneg (Nat.cast_nonneg (y i)) vp.le]
  obtain ⟨less,cover⟩ := round_new vp sn b many late tot tq Lhi strict
  have yi : y i = 0 := by
    by_contra! ne
    linarith only [xi,bad,less,le_mul_of_one_le_left vp.le
      (show (1 : ℝ) ≤ y i by exact_mod_cast Nat.pos_of_ne_zero ne)]
  have xeq : x i = T := by
    by_contra! ne
    rw [yi,Nat.cast_zero,zero_mul,add_zero] at bad
    have a := g i m
    linarith only [bad,room,Lhi,vp,show (T : ℝ)+1 ≤ x i by exact_mod_cast (show T+1 ≤ x i by omega)]
  have cap (j : ι) (jm : j ∈ N) : x j + y j ≤ T+1 := by
    rcases Nat.eq_zero_or_pos (y j) with l|l
    · rw [l,add_zero]; exact hi _ jm
    have c := H.minimum i m j jm l
    rw [xeq,yi,rate,rate,Nat.cast_zero,zero_mul,add_zero] at c
    have le : x j ≤ T := by
      exact_mod_cast (show (x j : ℝ) ≤ T by linarith only [c,le_mul_of_one_le_left vp.le (show (1 : ℝ) ≤ y j by exact_mod_cast l)])
    have le' : y j ≤ 1 := by
      have : (y j : ℝ) ≤ 1 := by
        apply le_of_mul_le_mul_right _ vp
        linarith only [c,show (T : ℝ) ≤ x j by exact_mod_cast g _ jm]
      exact_mod_cast this
    omega
  have p := Finset.sum_lt_sum cap ⟨i,m,by omega⟩
  rw [Finset.sum_add_distrib,H.stock,sum,Finset.sum_const,smul_eq_mul,Nat.mul_comm] at p
  exact not_lt.mpr cover p

end EFX.Board.Bridge
