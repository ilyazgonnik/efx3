import EFX.ReserveSlot
import EFX.Later

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

def rate (v : ℝ) (a b : ℕ) := (a : ℝ) + b*v

def Covers (v u : ℝ) (a b : ℕ) :=
  (0 < a → rate v a b - 1 ≤ u) ∧ (0 < b → rate v a b - v ≤ u)

def wallet (P : Board ι) (W : Finset ι) (x y : ι → ℕ) (i : ι) :=
  if i ∈ W then P.K i else rate (P.rho i) (x i) (y i)

theorem solve (quota : W.card = P.s 2)
    (sa : ∑ i ∈ Wᶜ, x i = P.s 0) (sb : ∑ i ∈ Wᶜ, y i = P.s 1)
    (safe : ∀ i j, j ∉ W → Covers (P.rho i) (wallet P W x y i) (x j) (y j)) :
    Solvable P.v P.s := by
  let Y : Allocation ι := fun i => if i ∈ W then single 2 else parcel (x i) 0 + parcel (y i) 1
  have nm : Names 0 1 2 := names_of_distinct (by decide) (by decide) (by decide)
  have amount (x : ι → ℕ) :
      (∑ i, if i ∈ W then 0 else x i) = ∑ i ∈ Wᶜ, x i := by
    rw [show Wᶜ = Finset.univ.filter (fun i => i ∉ W) by ext i; simp,Finset.sum_filter]
    simp
  have val (l k : ι) (notC : k ∉ W) :
      value (P.v l) (Y k) = rate (P.rho l) (x k) (y k) * P.v l 0 := by
    rw [show Y k = _ from if_neg notC,value_add,value_parcel,value_parcel,
      rate,add_mul,mul_assoc,P.rho_mul]
  have own (l : ι) : value (P.v l) (Y l) = wallet P W x y l * P.v l 0 := by
    by_cases s : l ∈ W
    · simp [Y,wallet,s,P.Kc]
    rw [val _ _ s,wallet,if_neg s]
  refine ⟨Y,?_,(fair_iff _ _).mpr ?_⟩
  · unfold Complete
    funext p
    rcases nm.cover p with rfl|rfl|rfl
    · simpa [supply,Y,ite_apply,single,parcel,amount] using sa
    · simpa [supply,Y,ite_apply,single,parcel,amount] using sb
    · simpa [supply,Y,ite_apply,single,parcel] using quota
  intro a b p hp
  by_cases c : b ∈ W
  · have e : p = 2 := by by_contra ne; simp [Y,c,single,Ne.symm ne] at hp
    rw [e,show Y b = _ from if_pos c,value_single]
    exact le_add_of_nonneg_left (value_nonneg (positive_nonnegative P.pos a) _)
  rw [val _ _ c,own]
  rcases nm.cover p with rfl|rfl|rfl
  · have l : 0 < x b := by simpa [Y,c,parcel] using hp
    have g := mul_le_mul_of_nonneg_right ((safe a b c).1 l) (P.pos a 0).le
    rw [sub_mul,one_mul] at g
    exact sub_le_iff_le_add.mp g
  · have l : 0 < y b := by simpa [Y,c,parcel] using hp
    have g := mul_le_mul_of_nonneg_right ((safe a b c).2 l) (P.pos a 0).le
    rw [sub_mul,P.rho_mul] at g
    exact sub_le_iff_le_add.mp g
  · simp [Y,c,parcel] at hp

theorem by_size {a b : ℕ} (h : a+b ≤ q+1) {u : ℝ}
    (lo : (q : ℝ) ≤ u) (hi : (q : ℝ)*v ≤ u) (pos : 0 ≤ v) : Covers v u a b := by
  have p : (a : ℝ) + b ≤ (q : ℝ) + 1 := by exact_mod_cast h
  unfold Covers rate
  constructor
  · intro _
    rcases le_total v 1 with hv|hv
    · linarith only [lo,p,mul_le_of_le_one_right (Nat.cast_nonneg b) hv]
    have n : (b : ℝ) ≤ q := by exact_mod_cast (show b ≤ q by omega)
    linarith only [hi,p,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr n)]
  · intro c
    rcases le_total v 1 with hv|hv
    · have n : (1 : ℝ) ≤ b := by exact_mod_cast c
      linarith only [lo,p,mul_le_of_le_one_right (sub_nonneg.mpr n) hv]
    linarith only [hi,mul_le_mul_of_nonneg_right p pos,
      le_mul_of_one_le_right (Nat.cast_nonneg a) hv]

theorem pureB {u : ℝ} (b : (q : ℝ)*v ≤ u) : Covers v u 0 (q+1) := by
  refine ⟨by simp,fun _ => ?_⟩
  simp only [rate,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
  linarith

theorem pureA {u : ℝ} {a : ℕ} (lo : (a : ℝ)-1 ≤ u) : Covers v u a 0 := by
  simpa [Covers,rate] using (show 0 < a → (a : ℝ)-1 ≤ u from fun _ => lo)

theorem can_pay (H : P.Book q t h X r) (c : i ∈ owners X) :
    (q : ℝ)*P.R i ≤ P.K i ∧ (q : ℝ) + P.surplus q t h i ≤ P.K i := by
  have a := H.choice i
  rw [(mem_owners X i).mp c] at a
  have b := P.surplusB q t h i
  rw [title_eq a] at b ⊢
  constructor <;> linarith only [b,H.base_le]

theorem covers_title (H : P.Book q t h X r) (c : i ∈ owners X)
    {a b : ℕ} (small : a+b ≤ q+1) : Covers (P.rho i) (P.K i) a b := by
  have e := (can_pay H c).1
  exact by_size small ((le_mul_of_one_le_right (Nat.cast_nonneg q) (P.one_R i)).trans e)
    ((mul_le_mul_of_nonneg_left (P.rho_le i) (Nat.cast_nonneg q)).trans e) (P.rho_pos i).le

end EFX.Board.Bridge
