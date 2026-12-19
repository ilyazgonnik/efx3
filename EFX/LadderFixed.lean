import EFX.LadderSingle

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


def rate (L : P.Ladder q t h X i j r a p d) (u : ι) :=
  if u ∈ L.pool d then quote p d u else L.charge u

variable {u v : ι}
include L

theorem dPool : d ∈ L.pool d := Finset.mem_insert_self _ _
theorem f_active (f : v ∈ L.pool d) : v ∈ L.active d := Finset.mem_union_left _ f
theorem g_active (g : v ∈ L.gset) : v ∈ L.active d := Finset.mem_union_right _ g
theorem other_active (e : v ∈ L.others d) : v ∈ L.active d :=
  L.f_active (Finset.mem_insert_of_mem e)
theorem f_rate (v : ι) (f : v ∈ L.pool d) : L.rate v = quote p d v := if_pos f
theorem g_rate (g : v ∈ L.gset) : L.rate v = L.charge v :=
  if_neg (fun e => Finset.disjoint_left.mp (L.apart L.donor) e g)
theorem d_rate : L.rate d = p := by rw [L.f_rate d L.dPool,quote,if_pos rfl]
theorem o_rate (e : v ∈ L.others d) : L.rate v = 0 := by
  rw [L.f_rate v (Finset.mem_insert_of_mem e),quote,if_neg (L.other_ne e)]

theorem active_due (H : ℝ) :
    (∑ l ∈ L.active d, ⌈H - L.rate l⌉₊) =
      (L.fset.card-1)*⌈H⌉₊ + ⌈H-p⌉₊ + L.extras H := by
  have f : (∑ l ∈ L.others d, ⌈H - L.rate l⌉₊) = (L.fset.card-1)*⌈H⌉₊ := by
    rw [← L.others_size d,← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun l e => by rw [L.o_rate e,sub_zero]
  have g : (∑ l ∈ L.gset, ⌈H - L.rate l⌉₊) = L.extras H :=
    Finset.sum_congr rfl fun l e => by rw [L.g_rate e]
  have ne : d ∉ L.others d := fun e => L.other_ne e rfl
  rw [active,Finset.sum_union (L.apart L.donor),g,pool,Finset.sum_insert ne,L.d_rate,f,
    Nat.add_comm ⌈H-p⌉₊]

theorem extras_zero {m : ℝ} (le : m ≤ (q : ℝ)-a) : L.extras m = 0 := by
  exact Finset.sum_eq_zero fun v _ => Nat.ceil_eq_zero.mpr
    (sub_nonpos.mpr (le.trans (L.g_lower v)))

theorem d_cost {x z : ℕ} (m : v ∈ L.gset) (_pos : 0 < z)
    (lt : L.charge v + z - 1 < p+x) :
    loss P d z (L.countB v) ≤ x + r*P.rho d := by
  have out := L.outer L.donor
  rw [lossF L.donor z (L.g_count m).1]
  have c : X v ≠ none := fun e => (Finset.mem_sdiff.mp m).2 ((mem_owners X v).mpr e)
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp c
  cases b
  · simp [countB,Dense.flag,hb]
    rw [charge,if_pos hb] at lt
    rcases L.bound.eq_or_lt with eq|ne
    · have Q := L.exactLast eq.symm ⟨v,(Finset.mem_sdiff.mp m).1,hb⟩
      have lt' : (z : ℝ) < x+1 := by linarith only [Q,lt]
      have hz : z < x+1 := by exact_mod_cast lt'
      have hh : (z : ℝ) ≤ x := by exact_mod_cast (show z ≤ x from by omega)
      rw [eq]
      linarith only [hh,P.rho_pos d]
    have nn : 0 ≤ (q : ℝ)-r-1 := by
      have s : (r : ℝ)+1 ≤ q := by exact_mod_cast ne
      linarith
    linarith only [mul_nonneg nn (sub_nonneg.mpr out),lt,L.save]
  simp [countB,Dense.flag,hb]
  rw [charge,if_neg (by simp [hb] : X v ≠ some false)] at lt
  linarith only [lt,L.save,L.premium,L.disc,
    mul_nonneg (sub_nonneg.mpr L.atLeast) (sub_nonneg.mpr out)]

theorem fixed (reg : L.omega ≤ 0 ∨ L.fset.card = 1)
    (low : L.start ≤ P.s 0) (high : P.s 0 ≤ L.finalA) :
    Solvable P.v P.s := by
  have lo : (∑ l ∈ L.active d, ⌈(q : ℝ)-a-L.rate l⌉₊) ≤ P.s 0 := by
    rw [L.active_due,L.extras_zero le_rfl,add_zero]
    have le : ⌈(q : ℝ)-a⌉₊ ≤ q := Nat.ceil_le.mpr (sub_le_self _ L.disc)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _).trans low
  have hi : P.s 0 ≤ ∑ l ∈ L.active d, ⌈h - L.rate l⌉₊ := by rw [L.active_due]; exact high
  obtain ⟨A,total,T⟩ := ticks _ _ d _ _ L.qh _ lo hi
  have df := L.f_active L.dPool
  have dl := T.low d df
  rw [L.d_rate] at dl
  have enough (u : ι) (m : u ∈ L.others d) : (q : ℝ)-a ≤ A u := by
    have l := T.low u (L.other_active m)
    rwa [L.o_rate m,zero_add] at l
  have old (v : ι) (f : v ∈ L.pool d) :
      L.Bill A v - 1 ≤ h ∧ ∀ w ∈ L.active d, L.Bill A v - 1 ≤ L.rate w + A w := by
    have e : L.Bill A v = L.rate v + A v := by rw [Bill,L.f_rate v f,add_comm]
    rw [e]
    by_cases z : 0 < A v
    · exact ⟨(T.cap v (L.f_active f) z).le,T.paid v (L.f_active f) z⟩
    have le : L.rate v ≤ (q : ℝ)-a := by
      rw [L.f_rate v f,quote]
      split
      · exact L.floorQ
      linarith only [L.first,L.floorQ]
    rw [Nat.eq_zero_of_not_pos z,Nat.cast_zero]
    exact ⟨by linarith only [le,L.qh],fun u m => by linarith only [le,T.low u m]⟩
  apply L.single (A := A) (Z := A)
  refine ⟨?_,?_,?_,fun v f => (old v f).1,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [active,Finset.sum_union (L.apart L.donor)] at total
  · intro v g pos
    rw [← L.g_rate g]
    exact T.cap _ (L.g_active g) pos
  · intro v gv pos u gu
    rw [← L.g_rate gv,← L.g_rate gu]
    exact T.paid _ (L.g_active gv) pos _ (L.g_active gu)
  · intro v f u g
    rw [← L.g_rate g]
    exact (old v f).2 _ (L.g_active g)
  · intro v f u g
    simpa only [L.o_rate g,zero_add] using (old v f).2 _ (L.other_active g)
  · intro v f
    have reg' : L.omega ≤ 0 := by
      apply reg.resolve_right
      intro one
      have e := Finset.card_pos.mpr (show (L.others d).Nonempty from ⟨v,f⟩)
      rw [L.others_size,one] at e
      omega
    have bound : (A v : ℝ)-1 < p + A d := by
      by_cases pos : 0 < A v
      · have z := T.first df v (L.other_active f) pos
        rwa [L.o_rate f,zero_add,L.d_rate] at z
      rw [Nat.eq_zero_of_not_pos pos,Nat.cast_zero]
      linarith only [L.first,Nat.cast_nonneg (A d) (α := ℝ)]
    have limit : (A v : ℝ) < A d + L.height + 2 := by linarith only [bound,reg',L.p_eq]
    have z : A v < A d + L.height + 2 := by exact_mod_cast limit
    have e : (A v : ℝ) ≤ A d + L.height + 1 := by
      exact_mod_cast (show A v ≤ A d + L.height + 1 from by omega)
    linarith only [e,L.bounds.1,
      mul_le_mul_of_nonneg_left L.gamma_rho (Nat.cast_nonneg r (α := ℝ))]
  · intro v g pos u f
    have le := T.paid _ (L.g_active g) pos _ (L.other_active f)
    rw [L.g_rate g,L.o_rate f,zero_add] at le
    have b := L.g_normal g u (A v)
    rw [L.fzero (L.other_f f),add_zero] at b
    exact b.trans le
  · intro v g pos
    have le := T.first df _ (L.g_active g) pos
    rw [L.g_rate g,L.d_rate] at le
    exact L.d_cost g pos le
  · intro u f
    have e := L.paid u
    rw [L.fzero (L.other_f f),add_zero] at e
    exact e.trans (enough _ f)
  linarith only [dl,L.save]

end Ladder
end EFX.Board
