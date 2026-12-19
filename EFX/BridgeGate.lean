import EFX.BridgeData
import EFX.BridgeGreedy

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

structure Gate (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j d : ι) (r z : ℕ) (v : ℝ) (w : ι) (a b : ℕ) : Prop extends
    Low P q t h X i j d r z v where
  outsider : w ∉ F P X
  height : a = ⌈(q : ℝ) - P.mixedBid q t h z w⌉₊
  best : ∀ l ∉ F P X, P.mixedBid q t h z l ≤ P.mixedBid q t h z w
  toll : b = ⌈((z : ℝ)-1)*v⌉₊

theorem gate_exists (U : Low P q t h X i j d r z v) :
    ∃ w a b, Gate P q t h X i j d r z v w a b := by
  have e : i ∈ (F P X)ᶜ := by simp [F,U.inside]
  obtain ⟨w,m,h⟩ := Finset.exists_max_image _ (P.mixedBid q t h z) ⟨_,e⟩
  exact ⟨w,_,_,U,Finset.mem_compl.mp m,rfl,fun l k => h l (Finset.mem_compl.mpr k),rfl⟩

theorem floor_pay (Q : P.Book q t h X r) {l : ι} (g : l ∈ P.G) (out : l ∉ owners X) :
    (q : ℝ)+P.surplus q t h l ≤ ((q : ℝ)+1)*P.rho l := by
  have ok := Q.choice l
  rcases e : X l with _|u
  · exact (out ((mem_owners X l).mpr e)).elim
  rw [e] at ok
  rw [P.rho_in g]
  cases u
  · rw [lower_eq ok]; linarith only [P.one_R l]
  rw [upper_eq ok]; linarith only [Q.premium]

namespace Gate
variable {w l : ι} {a b : ℕ} (U : Gate P q t h X i j d r z v w a b)
include U

theorem room : P.s 0 < q*((F P X).card-1)+a := by
  have k := U.toLow.boundBid w
  have y : (P.s 0 : ℝ) < ↑(q*((F P X).card-1)+a) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub U.toLow.num,Nat.cast_one,U.height]
    linarith only [k,Nat.le_ceil ((q : ℝ)-P.mixedBid q t h z w)]
  exact_mod_cast y

theorem apos : 0 < a := by
  have lo := U.toLow.manyA
  have hi := U.room
  rw [Nat.succ_mul] at lo
  omega

theorem sharp (m : l ∉ F P X) :
    (a : ℝ)+((z : ℝ)-1)*P.rho l+P.R l-1 ≤ q+P.surplus q t h l := by
  have y := Nat.ceil_lt_add_one (show 0 ≤ (q : ℝ)-P.mixedBid q t h z w from
    sub_nonneg.mpr ((P.mixed_max q t h w U.left U.toLow.zq).trans
      (by exact_mod_cast U.toLow.zq)))
  rw [← U.height] at y
  have k := U.best l m
  unfold mixedBid at k y
  linarith only [k,y]

theorem gain (many : 2 ≤ z) : q+1 ≤ a+z := by
  have low : P.mixedBid q t h z w < (z : ℝ) := by
    by_cases g : w ∈ P.G
    · rcases U.toLow.zq.eq_or_lt with eq|lt
      · subst z
        have b := U.toLow.boundBid w
        have l : (↑((q+1)*((F P X).card-1)) : ℝ) < P.s 0 := by exact_mod_cast U.toLow.manyA
        rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub U.toLow.num,Nat.cast_one] at l
        linarith only [b,l,show (1 : ℝ) ≤ (F P X).card by exact_mod_cast U.toLow.num]
      have gt : 1 < P.rho w :=
        lt_of_le_of_ne ((P.one_R w).trans (P.rho_in g).ge) (U.generic w).symm
      have mul := mul_pos (show 0 < (q : ℝ)-z by exact sub_pos.mpr (by exact_mod_cast lt))
        (sub_pos.mpr gt)
      rw [bid_in g]
      have k := P.margin_nn q t h w
      unfold margin at k
      linarith only [k,mul]
    have lt := lt_of_le_of_ne ((P.rho_le w).trans (P.outside g).le) (U.generic w)
    have mul := mul_lt_mul_of_pos_left lt
      (show 0 < (z : ℝ)-1 from sub_pos.mpr (by exact_mod_cast (show 1 < z from many)))
    rw [mixedBid,P.outside g]
    linarith only [mul,P.surplus_nn q t h w]
  have le := Nat.le_ceil ((q : ℝ)-P.mixedBid q t h z w)
  rw [← U.height] at le
  exact Nat.succ_le_of_lt (by exact_mod_cast (show (q : ℝ) < a+z by linarith))

theorem bmin : ((z : ℝ)-1)*v ≤ b := by rw [U.toll]; apply Nat.le_ceil
theorem bmax : (b : ℝ) < ((z : ℝ)-1)*v+1 := by
  rw [U.toll]
  apply Nat.ceil_lt_add_one
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast U.left)) U.toLow.vpos.le

theorem bsmall : b+1 ≤ z := by
  have one : (1 : ℝ) ≤ z := by exact_mod_cast U.left
  have cap : b ≤ z-1 := by
    rw [U.toll,Nat.ceil_le,Nat.cast_sub U.left,Nat.cast_one]
    exact mul_le_of_le_one_right (sub_nonneg.mpr one) U.toLow.vlt.le
  have := U.left
  omega

theorem pay {c k : ℕ} (m : l ∉ F P X) (le : k ≤ z) (pos : 0 < k)
    {p : ℝ} (one : p ≤ 1)
    (bound : (c : ℝ)+((k : ℝ)-1)*p ≤ q)
    (th : (c : ℝ)+((k : ℝ)-1)*p ≤ a+((z : ℝ)-1)*p) :
    Covers (P.rho l) ((q : ℝ)+P.surplus q t h l) c k := by
  rcases le_total (P.rho l) p with lo|hi
  · have sm := lo.trans one
    apply by_price sm
    · linarith only [bound,P.surplus_nn q t h l,mul_nonneg
        (sub_nonneg.mpr (show (1 : ℝ) ≤ k by exact_mod_cast pos)) ((P.rho_pos l).le.trans lo)]
    intro _
    unfold rate
    linarith only [P.surplus_nn q t h l,bound,mul_le_mul_of_nonneg_left lo
      (sub_nonneg.mpr (show (1 : ℝ) ≤ k by exact_mod_cast pos))]
  have fr := transfer_right hi (sub_le_sub_right (show (k : ℝ) ≤ z by exact_mod_cast le) 1) th
  unfold Covers rate
  constructor
  · intro _; linarith only [fr,U.sharp m,P.rho_le l]
  · intro _; linarith only [fr,U.sharp m,P.one_R l]

end Gate

end EFX.Board.Bridge
