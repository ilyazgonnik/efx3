import EFX.Entry

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a p : ℝ} {w l d : ι}

namespace RoundFill

/-- The lower roles are discounted a little more until some agent
takes the r-role at its true value. The parameter m is unchanged. -/
structure Sale (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (m a : ℝ) (w l : ι) : Prop extends P.Event q t h X i j r where
  many : 2 ≤ r
  mass : m ≤ r
  nonneg : 0 ≤ a
  nz : 0 ≤ m-a
  slack : ∀ b ∈ P.G, X b ≠ some false → a ≤ P.margin q t h b
  bid : ∀ b, (r : ℝ)*P.rho b ≤ m-a + P.funded q t h X a b
  upper : ∀ b ∉ P.G, P.mixedBid q t h r b ≤ (⌈m-a⌉₊ : ℝ)-((⌈h⌉₊ : ℝ)-h)
  out : ¬ P.lowerRole X w
  buyer : (r : ℝ)*P.rho l = m-a + P.funded q t h X a l
  moveside : w ≠ l → w ∈ P.G
  move : w ≠ l → P.lowerRole X l ∧
    (q : ℝ)*P.rho w = q-a + P.funded q t h X a w

def extra (q : ℕ) (h a : ℝ) : ℝ :=
  (⌈h-((q:ℝ)-a)⌉₊:ℝ) - ((⌈h⌉₊:ℝ)-q)

theorem gap (hq : (q : ℝ) ≤ h) (nn : 0 ≤ a) :
    extra q h a - 1 + ((⌈h⌉₊ : ℝ)-h) < a := by
  unfold extra
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ h-((q:ℝ)-a) by linarith)]

theorem exact_round {z : ℝ} (nn : 0 ≤ a) (hq : (q : ℝ) ≤ h)
    (le : p+a ≤ r) (high : (r:ℝ)-extra q h a < z) :
    p ≤ (⌈z⌉₊:ℝ) - ((⌈h⌉₊:ℝ)-h) := by
  have lt : (r:ℝ) + (⌈h⌉₊:ℝ) <
      (⌈z⌉₊:ℝ) + (⌈h-((q:ℝ)-a)⌉₊:ℝ) + q := by
    unfold extra at high
    linarith only [Nat.le_ceil z,high]
  have n : r + ⌈h⌉₊ < ⌈z⌉₊ + ⌈h-((q:ℝ)-a)⌉₊ + q := by exact_mod_cast lt
  have add : (r:ℝ) + (⌈h⌉₊:ℝ) + 1 ≤ (⌈z⌉₊:ℝ) + (⌈h-((q:ℝ)-a)⌉₊:ℝ) + q := by
    exact_mod_cast Nat.succ_le_of_lt n
  have cap := gap hq nn
  unfold extra at cap
  linarith only [add,cap,le]

theorem select (L : P.Ladder q t h X i j r a p d)
    (peak : P.Peak q t h r (a+p)) {u : ι} (f : u ∉ P.G)
    (fail : (q:ℝ)*(1-P.rho u) + P.surplus q t h u < extra q h a) :
    ∃ α w l, Sale P q t h X i j r (a+p) α w l := by
  classical
  have pos : 0 < a := by
    by_contra! z
    have eq := le_antisymm z L.disc
    rw [eq,extra,sub_zero] at fail
    have b : ⌈h-(q:ℝ)⌉₊ + q ≤ ⌈h⌉₊ := by
      rw [← Nat.le_sub_iff_add_le (Nat.le_ceil h |>.trans' L.hq |> Nat.cast_le.mp),Nat.ceil_le,
        Nat.cast_sub (Nat.cast_le.mp (L.hq.trans (Nat.le_ceil h)))]
      exact sub_le_sub (Nat.le_ceil _) le_rfl
    have br : (⌈h-(q:ℝ)⌉₊ : ℝ) + q ≤ (⌈h⌉₊ : ℝ) := by exact_mod_cast b
    linarith only [fail,br,P.margin_nn q t h u |>.trans_eq (show P.margin q t h u =
      (q:ℝ)*(1-P.rho u) + P.surplus q t h u by unfold margin; ring)]
  obtain ⟨y,ey⟩ := peak.attained
  have low : P.lowerRole X y := by
    by_cases gy : y ∈ P.G
    · refine ⟨gy,?_⟩
      by_contra e
      have ib := L.insideTop y gy
      rw [if_neg e] at ib
      linarith only [ib,ey,pos]
    linarith only [L.top y gy,ey,pos]
  let D := Finset.univ.filter fun b => ¬ P.lowerRole X b
  have mem (b : ι) : b ∈ D ↔ ¬ P.lowerRole X b := by simp [D]
  let T := fun b => (r:ℝ)*P.rho b - P.surplus q t h b
  let score := fun b => if b ∈ P.G then max (T b) (a+p-P.margin q t h b) else T b
  have fD (b : ι) (g : b ∉ P.G) : b ∈ D := (mem b).mpr (fun e => g e.1)
  obtain ⟨w,win,best⟩ := Finset.exists_max_image D score ⟨j,fD _ L.outside⟩
  let z := score w
  let α := a+p-z
  have rem : a+p-α = z := by unfold α; ring
  have top (b : ι) (nb : ¬ P.lowerRole X b) : T b ≤ z := by
    apply le_trans _ (best b ((mem b).mpr nb))
    unfold score; split
    · exact le_max_left _ _
    exact le_rfl
  have slack (b : ι) (g : b ∈ P.G) (ne : X b ≠ some false) : α ≤ P.margin q t h b := by
    have zle := best b ((mem b).mpr (fun e => ne e.2))
    rw [show score b = max (T b) (a+p-P.margin q t h b) from if_pos g] at zle
    change a+p-z ≤ _
    linarith only [(max_le_iff.mp zle).2,show z = score w from rfl]
  have ha : 0 ≤ α := by
    apply sub_nonneg.mpr
    have truele : T w ≤ a+p := by
      have z := peak.best w
      unfold T
      rw [mixedBid] at z
      linarith only [z,P.rho_le w]
    unfold z score
    split
    · exact max_le truele (sub_le_self _ (P.margin_nn _ _ _ _))
    exact truele
  have nz : 0 ≤ z := by
    apply le_trans _ (top j (fun e => L.outside e.1))
    have e := L.fzero L.nonempty
    rw [L.outside_net L.outside] at e
    unfold T
    rw [e,sub_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (P.rho_pos _).le
  have high : (r:ℝ) - extra q h a < z := by
    refine lt_of_lt_of_le ?_ (top u (fun e => f e.1))
    unfold T
    linarith only [fail,mul_nonneg (sub_nonneg.mpr L.atLeast) (sub_nonneg.mpr (L.outer f))]
  have bid (b : ι) : (r:ℝ)*P.rho b ≤ a+p-α + P.funded q t h X α b := by
    rw [funded,credit]
    by_cases e : P.lowerRole X b
    · have g := peak.best b
      rw [bid_in e.1] at g
      rw [if_pos e]
      linarith only [g]
    rw [if_neg e,rem]
    have t := top b e
    unfold T at t
    linarith only [t]
  have upper (b : ι) (g : b ∉ P.G) :
      P.mixedBid q t h r b ≤ (⌈a+p-α⌉₊ : ℝ)-((⌈h⌉₊ : ℝ)-h) := by
    rw [rem]
    exact (L.top b g).trans (exact_round L.disc L.hq (by linarith only [L.save]) high)
  have out := (mem w).mp win
  by_cases c : T w = z
  · refine ⟨α,w,w,L.toEvent,L.many,?_,ha,rem.symm ▸ nz,slack,bid,upper,out,?_,
      fun e => (e rfl).elim,fun e => (e rfl).elim⟩
    · linarith only [L.save]
    rw [rem,funded,credit,if_neg out]
    unfold T at c
    linarith only [c]
  have gr : w ∈ P.G := by
    by_contra g
    exact c (by simp [z,score,g])
  have ec : a+p-P.margin q t h w = z := by
    have z1 : z = max (T w) (a+p-P.margin q t h w) := if_pos gr
    rcases max_choice (T w) (a+p-P.margin q t h w) with e|e
    · exact (c (z1.trans e).symm).elim
    exact (z1.trans e).symm
  refine ⟨α,w,y,L.toEvent,L.many,?_,ha,rem.symm ▸ nz,slack,bid,upper,out,?_,fun _ => gr,fun _ => ⟨low,?_⟩⟩
  · linarith only [L.save]
  · rw [funded,credit,if_pos low]
    rw [bid_in low.1] at ey
    linarith only [ey]
  rw [funded,credit,if_neg out]
  unfold margin at ec
  unfold α
  linarith only [ec]

end RoundFill
end EFX.Board
