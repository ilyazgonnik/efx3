import EFX.Threshold

/-! An entire last layer on the two preferred sides.
Positions with C start d copies behind, counted in their preferred good.
Any bonus given to a C owner is in the owner's preferred type. -/
namespace EFX.Last
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {v : Values ι} {a b c : Good} {d q : ℕ} {G Z A B : Finset ι}

/-- A and B are the recipients of the remaining copies of a and b.
The last two conditions apply only if some C owner gets a bonus. -/
structure Layout (G Z A B : Finset ι) (d q : ℕ) : Prop where
  sep : Disjoint A B
  giveA : ∀ j ∈ Z, j ∈ A → j ∉ G ∧ ∀ i ∉ Z, (i ∉ G ∧ i ∈ A) ∨
    (i ∈ G ∧ i ∈ B) ∨ (d < q ∧ i ∈ A)
  giveB : ∀ j ∈ Z, j ∈ B → j ∈ G ∧ ∀ i ∉ Z, (i ∉ G ∧ i ∈ A) ∨
    (i ∈ G ∧ i ∈ B) ∨ (d < q ∧ i ∈ B)

structure Basis (v : Values ι) (a b c : Good) (G Z : Finset ι) (d q : ℕ) : Prop where
  n : Names a b c
  pos : Positive v
  depth : 1 ≤ d
  base : d ≤ q
  g : ∀ i ∈ G, v i a ≤ v i b
  f : ∀ i ∉ G, v i b ≤ v i a
  win : ∀ i ∈ Z, (d : ℝ) * big v a b i ≤ v i c
  lose : ∀ i ∉ Z, v i c ≤ ((d : ℝ)+1) * big v a b i

def line (D Z E : Finset ι) (d q : ℕ) (i : ι) :=
  (if i ∈ D then q - d * flag Z i else 0) + flag E i

def lot (a b c : Good) (G Z A B : Finset ι) (d q : ℕ) (i : ι) :=
  triple a b c (line Gᶜ Z A d q i) (line G Z B d q i) (flag Z i)

theorem line_sum (D Z E : Finset ι) (hd : d ≤ q) :
    (∑ i, line D Z E d q i) + d * (Z ∩ D).card = q * D.card + E.card := by
  rw [← sum_flag,← sum_flag,← sum_flag,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases g : i ∈ D <;> by_cases z : i ∈ Z <;> simp [line,flag,g,z]
  all_goals omega

variable (H : Basis v a b c G Z d q)
include H
theorem counts (A B : Finset ι) (i : ι) :
    lot a b c G Z A B d q i a = line Gᶜ Z A d q i ∧
    lot a b c G Z A B d q i b = line G Z B d q i ∧
    lot a b c G Z A B d q i c = flag Z i :=
  ⟨H.n.fst _ _ _,H.n.snd _ _ _,H.n.thd _ _ _⟩

theorem own (A B : Finset ι) (i : ι) :
    value (v i) (lot a b c G Z A B d q i) =
    ((q - d * flag Z i : ℕ) : ℝ) * big v a b i + (flag Z i : ℝ) * v i c +
      (flag A i : ℝ) * v i a + (flag B i : ℝ) * v i b := by
  obtain ⟨x,y,z⟩ := counts H A B i
  rw [H.n.utility,x,y,z]
  by_cases g : i ∈ G
  · simp only [line,Finset.mem_compl,if_pos g,if_neg (not_not.mpr g),
      Nat.cast_add,Nat.cast_zero,big,max_eq_right (H.g i g)]
    ring
  · simp only [line,Finset.mem_compl,if_pos g,if_neg g,Nat.cast_add,
      Nat.cast_zero,big,max_eq_left (H.f i g)]
    ring

theorem floors (A B : Finset ι) (i : ι) :
    let V := value (v i) (lot a b c G Z A B d q i)
    (q : ℝ)*big v a b i + (flag A i : ℝ)*v i a + (flag B i : ℝ)*v i b ≤ V ∧
    ((q : ℝ) - d - 1)*big v a b i + v i c ≤ V ∧
    (i ∈ Z → ((q : ℝ)-d)*big v a b i + v i c ≤ V) := by
  dsimp only
  rw [own H]
  have h1 := mul_nonneg (Nat.cast_nonneg (flag A i)) (H.pos i a).le
  have h2 := mul_nonneg (Nat.cast_nonneg (flag B i)) (H.pos i b).le
  have r := (H.pos i a).le.trans (show v i a ≤ big v a b i from le_max_left _ _)
  by_cases z : i ∈ Z
  · simp only [show flag Z i = 1 from if_pos z,Nat.mul_one,Nat.cast_sub H.base,Nat.cast_one,z,
      true_implies]
    constructor
    · linarith only [H.win i z]
    constructor <;> linarith only [h1,h2,r]
  · simp only [show flag Z i = 0 from if_neg z,Nat.mul_zero,Nat.sub_zero,Nat.cast_zero,z,
      false_implies,and_true]
    constructor <;> linarith only [H.lose i z,h1,h2]

theorem paid (A B : Finset ι) (i : ι) (x : Good)
    (hx : v i x ≤ big v a b i)
    (benefit : i ∉ Z → (i ∉ G ∧ i ∈ A) ∨ (i ∈ G ∧ i ∈ B) ∨
      (d < q ∧ v i x ≤ (flag A i : ℝ)*v i a + (flag B i : ℝ)*v i b)) :
    ((q : ℝ)-d)*v i x + v i c ≤ value (v i) (lot a b c G Z A B d q i) := by
  obtain ⟨f,_,z⟩ := floors H A B i
  have le := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr
    (show (d : ℝ) ≤ q by exact_mod_cast H.base))
  by_cases inZ : i ∈ Z
  · exact le_trans (add_le_add le le_rfl) (z inZ)
  have lim := H.lose i inZ
  rcases benefit inZ with ⟨ng,a'⟩|⟨g,b'⟩|⟨dep,cost⟩
  · have r := mul_nonneg (Nat.cast_nonneg (flag B i)) (H.pos i b).le
    rw [show flag A i = 1 from if_pos a',Nat.cast_one] at f
    have e : big v a b i = v i a := max_eq_left (H.f i ng)
    rw [e] at le f lim
    linarith only [le,f,lim,r]
  · have r := mul_nonneg (Nat.cast_nonneg (flag A i)) (H.pos i a).le
    rw [show flag B i = 1 from if_pos b',Nat.cast_one] at f
    have e : big v a b i = v i b := max_eq_right (H.g i g)
    rw [e] at le f lim
    linarith only [le,f,lim,r]
  · have depth : (d : ℝ) + 1 ≤ q := by exact_mod_cast (show d+1 ≤ q from dep)
    have step := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr depth)
    linarith only [step,cost,lim,f]

end EFX.Last



namespace EFX.Last
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {v : Values ι} {a b c : Good} {d q : ℕ} {G Z A B : Finset ι}

theorem size_line (G Z A B : Finset ι) (d q : ℕ) (j : ι) :
    line Gᶜ Z A d q j + line G Z B d q j =
      q - d * flag Z j + flag A j + flag B j := by
  by_cases m : j ∈ G <;> simp [line,m]
  all_goals omega

variable (H : Basis v a b c G Z d q) (L : Layout G Z A B d q)
include H L

theorem fair : Fair v (lot a b c G Z A B d q) := by
  intro i j p hp
  let Y := lot a b c G Z A B d q j
  let x := erase Y p
  have plus : x + single p = Y := erased_plus Y p hp
  obtain ⟨aY,bY,cY⟩ := counts H A B j
  have total : x a + x b + x c + 1 =
      q - d * flag Z j + flag A j + flag B j + flag Z j := by
    have sa := congrFun plus a
    have sb := congrFun plus b
    have sc := congrFun plus c
    change Y a = _ at aY
    change Y b = _ at bY
    change Y c = _ at cY
    rw [Pi.add_apply,aY] at sa
    rw [Pi.add_apply,bY] at sb
    rw [Pi.add_apply,cY] at sc
    have sz := size_line G Z A B d q j
    rcases H.n.cover p with e | e | e <;> subst p <;>
      simp [single,H.n.ab,H.n.ac,H.n.bc,H.n.ab.symm,H.n.ac.symm,H.n.bc.symm] at sa sb sc <;> omega
  have extra : flag A j + flag B j ≤ 1 := by
    by_cases h : j ∈ A
    · have m := Finset.disjoint_left.mp L.sep h
      simp [flag,h,m]
    · simpa [show flag A j = 0 from if_neg h] using flag_le B j
  have cz : x c ≤ flag Z j := by
    rw [← cY]
    exact Nat.sub_le _ _
  have z1 := flag_le Z j
  have ab : (x a : ℝ) * v i a + (x b : ℝ) * v i b ≤ ((x a : ℝ) + x b) * big v a b i := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
  have nn := (H.pos i a).le.trans (show v i a ≤ big v a b i from le_max_left _ _)
  obtain ⟨f,g,_⟩ := floors H A B i
  have dep := H.depth
  have qd := H.base
  change value (v i) x ≤ _
  rw [H.n.utility]
  by_cases z : x c = 0
  · have sz : x a + x b ≤ q := by
      by_cases h : j ∈ Z
      · rw [show flag Z j = 1 from if_pos h,Nat.mul_one] at total
        omega
      · rw [show flag Z j = 0 from if_neg h,Nat.mul_zero] at total
        omega
    have le := mul_le_mul_of_nonneg_right
      (show (x a : ℝ) + x b ≤ q by exact_mod_cast sz) nn
    rw [z,Nat.cast_zero,zero_mul,add_zero]
    have u := mul_nonneg (Nat.cast_nonneg (flag A i)) (H.pos i a).le
    have w := mul_nonneg (Nat.cast_nonneg (flag B i)) (H.pos i b).le
    linarith only [f,ab,le,u,w]
  have zc : x c = 1 := by omega
  have mem : j ∈ Z := by
    by_contra h
    rw [show flag Z j = 0 from if_neg h] at cz
    omega
  rw [show flag Z j = 1 from if_pos mem,Nat.mul_one] at total
  rw [zc,Nat.cast_one,one_mul]
  by_cases m : j ∈ A
  · obtain ⟨ng,bonus⟩ := L.giveA j mem m
    have notb := Finset.disjoint_left.mp L.sep m
    have xb : x b = 0 := by
      have e : Y b = 0 := bY.trans (by simp [line,ng,flag,notb])
      exact Nat.eq_zero_of_le_zero ((Nat.sub_le _ _).trans e.le)
    have pay := paid H A B i a (le_max_left _ _) (by
      intro out
      rcases bonus i out with f'|f'|⟨gt,inA⟩
      · exact Or.inl f'
      · exact Or.inr (Or.inl f')
      right; right
      rw [show flag A i = 1 from if_pos inA,Nat.cast_one,one_mul]
      exact ⟨gt,le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (H.pos i b).le)⟩)
    have xq : (x a : ℝ) ≤ (q : ℝ)-d := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show x a + d ≤ q by omega)
    rw [xb,Nat.cast_zero,zero_mul,add_zero]
    exact (add_le_add (mul_le_mul_of_nonneg_right xq (H.pos i a).le) le_rfl).trans pay
  by_cases u : j ∈ B
  · obtain ⟨jg,bonus⟩ := L.giveB j mem u
    have xa : x a = 0 := by
      have e : Y a = 0 := aY.trans (by simp [line,jg,flag,m])
      exact Nat.eq_zero_of_le_zero ((Nat.sub_le _ _).trans e.le)
    have pay := paid H A B i b (le_max_right _ _) (by
      intro out
      rcases bonus i out with f'|f'|⟨gt,inB⟩
      · exact Or.inl f'
      · exact Or.inr (Or.inl f')
      right; right
      rw [show flag B i = 1 from if_pos inB,Nat.cast_one,one_mul]
      exact ⟨gt,le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (H.pos i a).le)⟩)
    have xq : (x b : ℝ) ≤ (q : ℝ)-d := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show x b + d ≤ q by omega)
    rw [xa,Nat.cast_zero,zero_mul,zero_add]
    exact (add_le_add (mul_le_mul_of_nonneg_right xq (H.pos i b).le) le_rfl).trans pay
  rw [show flag A j = 0 from if_neg m,show flag B j = 0 from if_neg u] at total
  have bound : (x a : ℝ)+x b ≤ (q : ℝ)-d-1 := by
    rw [le_sub_iff_add_le,le_sub_iff_add_le]
    exact_mod_cast (show x a + x b + 1 + d ≤ q by omega)
  exact (add_le_add (ab.trans (mul_le_mul_of_nonneg_right bound nn)) le_rfl).trans g

theorem complete {s : Bundle}
    (sa : q * Gᶜ.card + A.card = s a + d * (Z ∩ Gᶜ).card)
    (sb : q * G.card + B.card = s b + d * (Z ∩ G).card)
    (sc : Z.card = s c) : Solvable v s := by
  refine ⟨lot a b c G Z A B d q,?_,fair H L⟩
  unfold Complete supply
  funext p
  rcases H.n.cover p with e|e|e
  · subst p
    have h := Nat.add_right_cancel ((line_sum Gᶜ Z A H.base).trans sa)
    simpa only [lot,H.n.fst] using h
  · subst p
    have h := Nat.add_right_cancel ((line_sum G Z B H.base).trans sb)
    simpa only [lot,H.n.snd] using h
  · subst p
    simp only [lot,H.n.thd,sum_flag,sc]

end EFX.Last
