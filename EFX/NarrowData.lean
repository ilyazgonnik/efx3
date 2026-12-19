import EFX.BidFirstAfter
import EFX.Tint

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

structure Base (L : P.Ladder q t h X i j r a p d) (n R : ℕ) : Prop where
  lower : (q : ℝ) < h
  narrow : h + a < q + 1
  strict : ∀ l, P.rho l ≠ 1
  small : n + P.s 2 < R
  positive : 0 < n
  bound : R ≤ r
  stockA : P.s 0+n = L.fset.card*(q+1)
  stockB : P.s 1 = L.gset.card*(q+1)+R
  after : L.endA < P.s 0
  equation : R + L.extras h = r

namespace Base
variable (D : Base L n R)
include D

theorem ceiling : ⌈h⌉₊ = q+1 := by
  have low : q < ⌈h⌉₊ := Nat.lt_ceil.mpr D.lower
  have upper : ⌈h⌉₊ ≤ q+1 := Nat.ceil_le.mpr (by
    rw [Nat.cast_add,Nat.cast_one]; linarith only [L.disc,D.narrow])
  omega

theorem floor_eq : ⌊h⌋₊ = q := by
  have le := floor_ge L
  have lt : (⌊h⌋₊ : ℝ) < (q : ℝ)+1 := by
    linarith only [L.disc,D.narrow,Nat.floor_le (zero_le_one.trans (P.unit.trans L.floor))]
  have ne : ⌊h⌋₊ < q+1 := by exact_mod_cast lt
  omega

theorem margin : h < q+t := by linarith only [L.premium,L.disc,D.narrow]
theorem boundR : R ≤ q := D.bound.trans L.bound
theorem other (e : u ∉ P.G) : P.rho u < 1 := (rhoF e).lt_of_ne (D.strict u)
theorem inside (e : u ∈ P.G) : 1 < P.rho u := (rhoG e).lt_of_ne (D.strict u).symm

theorem raised (g : u ∈ P.G) (out : X u ≠ none) :
    h + L.net u < ((q : ℝ)+1)*P.rho u := by
  have eq := netG L.toEvent a g out
  change (bcount P q X u : ℝ) * P.rho u = BidFirst.rate q t X a u + L.net u at eq
  rcases e : X u with _|s
  · exact (out e).elim
  cases s
  · simp [BidFirst.rate,bcount,Jump.b,e,g] at eq
    linarith only [eq,D.inside g,D.narrow]
  simp [BidFirst.rate,bcount,Jump.b,e,g] at eq
  linarith only [eq,D.margin]

theorem upper (g : u ∈ P.G) (out : X u ≠ none) : P.K u < ((q : ℝ)+1)*P.rho u :=
  (L.first_support.title u).trans_lt (D.raised g out)

theorem title (_g : u ∈ P.G) (c : X u = none) : (q : ℝ)*P.rho u < P.K u := by
  rw [L.title c]
  linarith only [L.paid u,D.lower,L.disc]

end Base

theorem extras (L : P.Ladder q t h X i j r a p d) (narrow : h+a < q+1)
    (low : (q : ℝ) < h) :
    L.extras h + (uppers X).card = L.gset.card := by
  have sub : uppers X ⊆ L.gset := L.toEvent.book.hit.extra
  have same (u : ι) (e : u ∈ L.gset) : ⌈h - L.charge u⌉₊ + flag (uppers X) u = 1 := by
    have n := (Finset.mem_sdiff.mp e).2
    cases c : X u with
    | none => exact (n ((mem_owners X _).mpr c)).elim
    | some s =>
      cases s
      · have high : ⌈h - ((q : ℝ)-a)⌉₊ ≤ 1 := Nat.ceil_le.mpr
          (by rw [Nat.cast_one]; linarith only [narrow])
        have pos : 0 < ⌈h - ((q : ℝ)-a)⌉₊ := Nat.ceil_pos.mpr (by linarith only [low,L.disc])
        simp [Ladder.charge,c,flag]; omega
      have zero : ⌈h - (q+t)⌉₊ = 0 := Nat.ceil_eq_zero.mpr (by linarith only [narrow,L.disc,L.premium])
      simp [Ladder.charge,c,flag,zero]
  have e := Finset.sum_congr (rfl : L.gset = L.gset) same
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at e
  rw [← sum_flag,← Finset.sum_subset (Finset.subset_univ L.gset) (f := flag (uppers X)) (by intro l _ ne; simp [flag,show l ∉ uppers X from fun f => ne (sub f)])]
  exact e

theorem promote {Z : Finset ι} {c : ℝ} (I : P.Input Z c) (T : P.Tinted)
    (E : P.Interior q t h X i j r) (L : P.Ladder q t h X i j r a p d)
    (narrow : h+a < q+1) (endpt : L.endA < P.s 0) (no : ¬ Solvable P.v P.s) :
    ∃ n R, Base L n R := by
  have low : (q : ℝ) < h := L.hq.lt_of_ne ((L.toEvent.regular T).nonint q).symm
  have upper : h ≤ q+1 := by linarith only [L.disc,narrow]
  have small : P.s 0 < L.fset.card*(q+1) := by
    rw [Nat.mul_comm]
    exact (E.unit upper).1
  have ex := extras L narrow low
  have eq : ⌈h⌉₊ = q+1 := by
    have k := Nat.lt_ceil.mpr low
    have z : ⌈h⌉₊ ≤ q+1 := Nat.ceil_le.mpr (by simpa using upper)
    omega
  have cost : P.s 0 < L.fset.card*⌈h⌉₊ + L.extras h := by rw [eq]; omega
  have cr := L.after_end endpt cost no
  rw [eq] at cr
  let n := L.fset.card*(q+1)-P.s 0
  let R := r - L.extras h
  refine ⟨n,R,low,narrow,?_,by unfold n R; omega,Nat.sub_pos_of_lt small,
    Nat.sub_le _ _,Nat.add_sub_of_le small.le,?_,endpt,by unfold R; omega⟩
  · intro l g
    have k := P.rho_mul l
    rw [g,one_mul] at k
    exact I.distinct l (by decide : (0 : Good) ≠ 1) k
  have b : P.s 1 = q*L.gset.card + (uppers X).card + r := L.stock
  rw [Nat.mul_comm L.gset.card,Nat.succ_mul]
  unfold R; omega

end EFX.Board.Narrow
