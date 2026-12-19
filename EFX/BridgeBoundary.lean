import EFX.BridgeFloor

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

variable {s q A T a b : ℕ}

theorem boundary_arith
    (sm : v < 1) (two : 2 ≤ s)
    (many : (q+1)*(s-1) < A) (late : ((q : ℝ)+1)*v*s ≤ A+z*v)
    (below : A+b < (T+1)*s) (bmin : ((z : ℝ)-1)*v ≤ b)
    (hard : (T : ℝ) < q*v) :
    A+b+1 = (T+1)*s ∧ (b : ℝ) < z*v ∧ 1 < 2*v := by
  have sn : (2 : ℝ) ≤ s := by exact_mod_cast two
  have aq : ((q : ℝ)+1)*(s-1) < A := by
    have c : (↑((q+1)*(s-1)) : ℝ) < A := by exact_mod_cast many
    rwa [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at c
  have sq : (q : ℝ)*s - T*s ≤ q := by
    linarith only [aq,show (A : ℝ)+b+1 ≤ ((T : ℝ)+1)*s by exact_mod_cast below,
      Nat.cast_nonneg b (α := ℝ)]
  have shortfall : (s : ℝ)*(1-v) < 1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg q)
    linarith only [sq,mul_lt_mul_of_pos_right hard (show 0 < (s : ℝ) by linarith only [sn])]
  have small : ((T : ℝ)+1)*s < A+z*v+1 := by
    linarith only [shortfall,late,
      mul_lt_mul_of_pos_right hard (show 0 < (s : ℝ) by linarith only [sn])]
  have next : (T+1)*s < A+b+2 := by
    exact_mod_cast (show ((T : ℝ)+1)*s < A+b+2 by linarith only [small,bmin,sm])
  have eq : A+b+1 = (T+1)*s := by omega
  have n : (A : ℝ)+b+1 = ((T : ℝ)+1)*s := by exact_mod_cast eq
  refine ⟨eq,by linarith only [n,small],?_⟩
  linarith only [shortfall,mul_le_mul_of_nonneg_right sn (sub_nonneg.mpr sm.le)]

omit [Fintype ι] in
theorem Fill.dominates (H : Fill v N x y z)
    (dm : d ∈ N) (xd : x d = a)
    (xa : ∑ l ∈ N,x l = A) (high : ∀ i ∈ N, i ≠ d → T ≤ x i)
    (maxA : ∀ l ∈ N,x l ≤ T+1)
    (vp : 0 < v) (sm : v < 1) (many : (q+1)*(N.card-1) < A)
    (late : ((q : ℝ)+1)*v*N.card ≤ A+z*v)
    (below : A+b < (T+1)*N.card) (eq : a+b = T+1)
    (zp : 0 < z) (gain : q+1 ≤ a+z) (bmin : ((z : ℝ)-1)*v ≤ b)
    (bmax : (b : ℝ) < ((z : ℝ)-1)*v+1) (im : i ∈ N) :
    (T : ℝ) ≤ rate v (x i) (y i) ∧ (q : ℝ)*v ≤ rate v (x i) (y i) := by
  have nn := Finset.card_pos.mpr ⟨_,dm⟩
  have manyN : 2 ≤ N.card := by
    by_contra! lo
    have c : N.card = 1 := by omega
    rw [c,Nat.mul_one] at below
    have l := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) dm
    rw [xd,xa] at l
    omega
  have both : (a : ℝ)+b = T+1 := by exact_mod_cast eq
  have cap : (q : ℝ)+1 ≤ a+(z : ℝ) := by exact_mod_cast gain
  have min : (T : ℝ) ≤ rate v (x i) (y i) := by
    by_contra! bad
    have zero (k : ι) (m : k ∈ N.erase d) : y k = 0 := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp m
      by_contra! no
      have low := H.minimum i im k mem (Nat.pos_of_ne_zero no)
      rw [rate] at low
      have h : (T : ℝ) ≤ x k := by exact_mod_cast high k mem ne
      have one : (1 : ℝ) ≤ y k := by exact_mod_cast Nat.pos_of_ne_zero no
      linarith only [low,h,bad,le_mul_of_one_le_left vp.le one]
    have all := H.stock
    rw [← Finset.sum_erase_add _ _ dm,Finset.sum_eq_zero zero,zero_add] at all
    have zp : 0 < y d := by
      rwa [all]
    have bound := H.minimum i im d dm zp
    rw [rate,xd,all] at bound
    linarith only [both,bmax,bad,bound]
  refine ⟨min,?_⟩
  rcases le_or_gt ((q : ℝ)*v) T with cheap|hard
  · exact cheap.trans min
  obtain ⟨size,strong,half⟩ := boundary_arith sm manyN many late below bmin hard
  have highPrice : (q : ℝ)*v+v < T+1 := by
    have small := show (A : ℝ)+b+1 ≤ ((T : ℝ)+1)*N.card by exact_mod_cast below
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg N.card)
    linarith only [late,small,bmin,sm]
  by_contra! bad
  have ordinary (k : ι) (km : k ∈ N.erase d) : x k + y k ≤ T+1 := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp km
    rcases Nat.eq_zero_or_pos (y k) with e|e
    · rw [e,add_zero]; exact maxA _ mem
    have val := H.minimum i im k mem e
    rw [rate] at val
    have m : (T : ℝ) ≤ x k := by exact_mod_cast high k mem ne
    have n : (x k : ℝ) < T+1 := by
      linarith only [bad,highPrice,val,vp,le_mul_of_one_le_left vp.le
        (show (1 : ℝ) ≤ y k by exact_mod_cast e)]
    have p : x k ≤ T := Nat.le_of_lt_succ (by exact_mod_cast n)
    have y1 : y k ≤ 1 := by
      by_contra! y2
      have two : (2 : ℝ) ≤ y k := by exact_mod_cast y2
      linarith only [bad,highPrice,val,half,m,mul_le_mul_of_nonneg_right two vp.le]
    omega
  have n := H.stock
  rw [← Finset.sum_erase_add _ _ dm] at n xa
  rw [xd] at xa
  have sizeeq : (T+1)*(N.card-1) + (T+1) = (T+1)*N.card := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel nn]
  by_cases id : i = d
  · subst i
    have k := Finset.sum_le_sum ordinary
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem dm,
      Nat.mul_comm] at k
    have le : (z : ℝ) ≤ y d + (1 : ℝ) := by exact_mod_cast (show z ≤ y d + 1 by omega)
    rw [rate,xd] at bad
    linarith only [bad,mul_le_mul_of_nonneg_right cap vp.le,
      mul_le_mul_of_nonneg_right le vp.le,mul_le_of_le_one_right (Nat.cast_nonneg a) sm.le]
  have strict : x i + y i < T+1 := by
    unfold rate at bad
    have floor : (T : ℝ) ≤ x i := by exact_mod_cast high _ im id
    have u : x i ≤ T := Nat.le_of_lt_succ (by
      exact_mod_cast (show (x i : ℝ) < T+1 by
        linarith only [bad,highPrice,vp,mul_nonneg (Nat.cast_nonneg (y i)) vp.le]))
    have w : y i = 0 := by
      by_contra! ne
      linarith only [bad,highPrice,half,floor,le_mul_of_one_le_left vp.le
        (show (1 : ℝ) ≤ y i by exact_mod_cast Nat.pos_of_ne_zero ne)]
    omega
  have bnd := Finset.sum_lt_sum ordinary ⟨i,Finset.mem_erase.mpr ⟨id,im⟩,strict⟩
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem dm,
    Nat.mul_comm] at bnd
  have same : y d = z := by omega
  have positive : 0 < y d := by omega
  have val := H.minimum i im d dm positive
  rw [rate,xd,same] at val
  have zero : y i = 0 := by have := high _ im id; omega
  rw [rate,zero,Nat.cast_zero,zero_mul] at val
  have lim : (x i : ℝ) ≤ T := by exact_mod_cast (show x i ≤ T by omega)
  linarith only [val,lim,strong,both,sm]

end EFX.Board.Bridge
