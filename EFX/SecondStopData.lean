import EFX.SecondFinish

/-! Interfaces for stopping before any C receives B, replacing low positions,
and restoring the layers after the remaining B copies have been assigned. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

open Selection

def intense (P : Board ι) (q : ℕ) (h a : ℝ) (X : ι → Jump.Pick) :=
  P.G.filter (fun k => X k = some false ∧ h+a-q < P.R k)

def protectedF (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ) (u : ι) :=
  max ((⌊h⌋₊ : ℝ) + net P q t h X a u) (P.K u)

structure Stopped (_L : Frame P q t h X i j r a l w b m)
    (z : ℕ) (Y : Allocation ι) (d : ι) (V C : Finset ι) : Prop where
  side : d ∉ P.G
  lows : V ⊆ P.Gᶜ
  titles : C ⊆ P.Gᶜ
  omitV : d ∉ V
  omitC : d ∉ C
  disjoint : Disjoint V C
  count : V.card = m
  copies : C.card = (P.Gᶜ ∩ owners X).card
  donor : ∃ y, z ≤ y ∧ y < w ∧ Y d = ab (⌊h⌋₊-b) y
  low : ∀ v ∈ V, ∃ y, 0 < y ∧ y + z ≤ w ∧ Y v = ab ⌊h⌋₊ y
  title : ∀ v ∈ C, Y v = cb 0
  other : ∀ v ∉ P.G, v ≠ d → v ∉ V → v ∉ C →
    Y v = ab (⌊h⌋₊+1) 0 ∧ net P q t h X a v = 0
  paid : ∀ u ∉ P.G, protectedF P q t h X a u ≤ bill P u (Y u)
  safe : ∀ u ∉ P.G, ∀ v ∉ P.G, Safe P u (bill P u (Y u)) (Y v)
  budget : (∑ k ∈ P.Gᶜ, Y k 0) + (∑ k, height P q t h X a k) + l*P.Gᶜ.card = P.s 0
  extra : (∑ k ∈ P.Gᶜ, Y k 1) + P.s 2 < w

structure RepairF (_L : Frame P q t h X i j r a l w b m)
    (z p : ℕ) (Y : Allocation ι) (d : ι) (A : Finset ι) (W : Allocation ι) : Prop where
  side : A ⊆ P.Gᶜ
  active : d ∈ A
  donor : ∃ y, z ≤ y ∧ W d = ab (⌊h⌋₊-b) y
  low : ∀ v ∈ A, v ≠ d → ∃ y, 0 < y ∧ W v = ab ⌊h⌋₊ y
  fixed : ∀ v ∉ P.G, v ∉ A →
    W v = ab (⌊h⌋₊+1) 0 ∨ W v = cb 0 + single 0
  paid : ∀ u ∉ P.G, protectedF P q t h X a u ≤ bill P u (W u)
  frozen : ∀ u ∉ P.G, u ∉ A → (⌊h⌋₊ : ℝ)+1 + net P q t h X a u ≤ bill P u (W u)
  safe : ∀ u ∉ P.G, ∀ v ∉ P.G, Safe P u (bill P u (W u)) (W v)
  Acount : (∑ k ∈ P.Gᶜ, W k 0) = (∑ k ∈ P.Gᶜ, Y k 0) + p + (P.Gᶜ ∩ owners X).card
  Bcount : (∑ k ∈ P.Gᶜ, W k 1) + p ≤ ∑ k ∈ P.Gᶜ, Y k 1
  Ccount : (∑ k ∈ P.Gᶜ, W k 2) = (P.Gᶜ ∩ owners X).card

structure RepairG (_L : Frame P q t h X i j r a l w b m)
    (T : Finset ι) (W : Allocation ι) : Prop where
  own : ∀ u ∈ P.G, h + net P q t h X a u ≤ bill P u (W u)
  safe : ∀ u ∈ P.G, ∀ v ∈ P.G, Safe P u (bill P u (W u)) (W v)
  outer : ∀ u ∉ P.G, ∀ v ∈ P.G, Covered P l u v (protectedF P q t h X a u) (W v)
  Acount : (∑ k ∈ P.G, W k 0) + T.card * ⌈h+a-q⌉₊ = ∑ k, height P q t h X a k
  Bcount : (∑ k ∈ P.G, W k 1) = Jump.B P.G q X + (P.G ∩ owners X).card + T.card
  Ccount : (∑ k ∈ P.G, W k 2) = (P.G ∩ owners X).card

end EFX.Board.BidFirst.Shifted
