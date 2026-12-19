import EFX.IntegerCrossG

/-! Comparing deletion bills at a crossing stage. The special early
assignments may lack a uniform bonus price, but no lower recipient with
a bonus has A at that time. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense IntegerCross
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w m : ℕ} {t h a β : ℝ} {X : ι → Jump.Pick} {i j u x : ι}
variable {W V : Finset ι}

namespace CrossG

variable (S : Phase P q h X a W V b β)
variable (E : P.Event q t h X i j r) (H : Support P q t h X a)
variable (bare : h ≤ q + t)

include E S

theorem own (g : u ∈ P.G) :
    h + net P q t h X a u ≤ BidFirst.bill P u (give P q t h X a W V b u) ∧
    (u ∈ W ∨ P.rho u ≤ β → h + net P q t h X a u + P.rho u - β ≤
       BidFirst.bill P u (give P q t h X a W V b u)) := by
  by_cases c : X u = none
  · rw [give,if_pos c,cb_bill,netTitle E a c]
    by_cases iw : u ∈ W
    · rw [flag,if_pos iw,Nat.cast_one]
      constructor
      · linarith only [P.rho_pos u]
      · intro _; linarith only [S.one]
    · rw [flag,if_neg iw,Nat.cast_zero]
      constructor
      · linarith
      · intro o; linarith only [o.resolve_left iw]
  have basic := height_own E a g c
  by_cases iw : u ∈ W
  · by_cases low : X u = some false
    · have d := netG E a g c
      rw [count_low g low,rate,if_pos low] at d
      rw [granted g low iw,ab_bill,Nat.cast_add q,Nat.cast_one]
      have l := (raise_cap S u).1
      have f := S.takes u iw ((low_iff g).mpr low)
      constructor
      · linarith only [d,l,f]
      · intro _; linarith only [d,l]
    · have miss : u ∉ W ∩ oldLower P X :=
        fun e => low ((low_iff g).mp (Finset.mem_inter.mp e).2)
      rw [give,if_neg c,if_neg miss,show flag W u = 1 by exact if_pos iw,ab_bill,Nat.cast_add,Nat.cast_one]
      constructor
      · linarith only [basic,P.rho_pos u]
      · intro _; linarith only [basic,S.one]
  · rw [ordinary c iw,ab_bill]
    refine ⟨basic,?_⟩
    intro o
    linarith only [basic,o.resolve_left iw]

include H

theorem upper_paid (g : u ∈ P.G) (up : X x = some true) (xw : x ∈ W) :
    ((q:ℝ)+1)*P.rho u ≤ BidFirst.bill P u (give P q t h X a W V b u) := by
  have enough (o : u ∈ W ∨ P.rho u ≤ β) :
      ((q:ℝ)+1)*P.rho u ≤ BidFirst.bill P u (give P q t h X a W V b u) := by
    linarith only [(own S E g).2 o,H.lowG g,S.price]
  by_cases iw : u ∈ W
  · exact enough (Or.inl iw)
  cases k : X u with
  | none =>
    have nl : x ∉ oldLower P X := by simp [oldLower,up]
    have nc : x ∉ P.G ∩ owners X := by simp [up]
    have uc : u ∈ P.G ∩ owners X := by simp [g,k]
    exact enough (Or.inr (S.upper x xw nl nc u uc iw))
  | some e =>
    cases e
    · exact enough (Or.inr (S.low u ((low_iff g).mpr k) iw))
    · rw [ordinary (by simp [k]) iw,ab_bill,count_up g k,Nat.cast_add,Nat.cast_one]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)

include bare

theorem guard (g : u ∈ P.G) (gx : x ∈ P.G) :
    Safe P u (BidFirst.bill P u (give P q t h X a W V b u))
      (give P q t h X a W V b x) := by
  have own' := (own S E g).1
  by_cases c : X x = none
  · rw [show give P q t h X a W V b x = cb (flag W x) by simp [give,c]]
    exact (cb_safe (flag_le W x) (H.title u) (H.one E u)).mono own'
  by_cases xw : x ∈ W
  · cases k : X x with
    | none => exact (c k).elim
    | some e =>
      cases e
      · rw [granted gx k xw]
        have cap (pos : 0 < b + flag V x) :
            ((b + flag V x : ℕ) : ℝ) + (↑(q+1 : ℕ))*P.rho u ≤
            BidFirst.bill P u (give P q t h X a W V b u) + 1 := by
          have o : u ∈ W ∨ P.rho u ≤ β :=
            or_iff_not_imp_left.mpr (S.all (donor x pos) u g)
          rw [Nat.cast_add q,Nat.cast_one]
          linarith only [(own S E g).2 o,(raise_cap S x).2,H.lowG g]
        apply ab_safe cap
        by_cases pos : 0 < b + flag V x
        · linarith only [cap pos,rhoG g]
        rw [Nat.eq_zero_of_not_pos pos,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
        linarith only [own',H.lowG g,S.one,S.price]
      · rw [upper bare gx k xw]
        apply ab_safe (by simp)
        push_cast
        linarith only [upper_paid S E H g k xw]
  · rw [ordinary c xw]
    exact (ordinary_safe E H u gx c).mono own'

theorem outer (f : u ∉ P.G) (gx : x ∈ P.G) :
    Safe P u (h + net P q t h X a u) (give P q t h X a W V b x) := by
  by_cases c : X x = none
  · rw [give,if_pos c]
    exact cb_safe (flag_le W x) (H.title u) (H.one E u)
  by_cases xw : x ∈ W
  · have fbound := H.lower u f
    have nf := netF q t h X a f
    cases k : X x with
    | none => exact (c k).elim
    | some e =>
      cases e
      · rw [granted gx k xw]
        apply ab_safe
        · intro _
          rw [Nat.cast_add q,Nat.cast_one]
          linarith only [fbound,nf,(raise_cap S x).2,rhoF f,S.one]
        · rw [Nat.cast_add q,Nat.cast_one]
          linarith only [fbound,nf,(raise_cap S x).2,rhoF f,S.one]
      · rw [upper bare gx k xw]
        apply ab_safe (by simp)
        push_cast
        linarith only [fbound,nf,rhoF f,S.one,S.price]
  · rw [ordinary c xw]
    exact ordinary_safe E H u gx c

end CrossG
end EFX.Board.Selection
