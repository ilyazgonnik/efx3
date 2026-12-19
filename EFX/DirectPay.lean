import EFX.DirectData

noncomputable section
namespace EFX.Board.Selection
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n y : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Z U V : Finset ι}

namespace Direct
variable (L : Frame P q t h X i j r a l w b m)
include L

theorem pay_top (g : u ∈ P.G) (a1 : u ∈ tops P q h X a)
    (bare : h ≤ q+t) :
    h + net P q t h X a u ≤ ((q:ℝ)+1)*P.rho u := by
  have val := netG L.toEvent a g (topG L.toEvent a1).2
  rcases Finset.mem_union.mp a1 with up|pr
  · have e := (mem_uppers _ _).mp up
    rw [CrossG.count_up g e,rate,if_neg (show X u ≠ some false by simp [e])] at val
    push_cast at val
    linarith only [val,bare]
  obtain ⟨_,eq,hi⟩ := promo pr
  rw [CrossG.count_low g eq,rate,if_pos eq] at val
  linarith only [hi,val]

theorem top_bill (bare : h ≤ q+t) (e : u ∈ tops P q h X a)
    (d : ι) (Z U V : Finset ι) (n y : ℕ) :
    h+net P q t h X a u ≤ BidFirst.bill P u (give P q t h X a d Z U V n y u) ∧
    ((q:ℝ)+1)*P.rho u ≤ BidFirst.bill P u (give P q t h X a d Z U V n y u) := by
  have own := pay_top L (topG L.toEvent e).1 e bare
  rw [give,if_pos e,ab_bill]
  push_cast
  have more := mul_nonneg (Nat.cast_nonneg (flag V u) (α:=ℝ)) (P.rho_pos u).le
  constructor <;> linarith only [own,more]

theorem safe_top (u v : ι) (e : v ∈ tops P q h X a) (d : ι) (Z U V : Finset ι)
    (n y : ℕ) (z : ℝ) (lo : L.low u ≤ z) (hi : V.Nonempty → ((q:ℝ)+1)*P.rho u ≤ z) :
    Safe P u z (give P q t h X a d Z U V n y v) := by
  rw [give,if_pos e]
  apply ab_safe (by simp)
  by_cases mem : v ∈ V
  · rw [flag,if_pos mem]
    push_cast; linarith only [hi ⟨v,mem⟩]
  rw [flag,if_neg mem]
  push_cast
  by_cases g : u ∈ P.G
  · have ok := L.first_support.floor L.toEvent u
    rw [← P.rho_in g] at ok
    rw [Frame.low,if_pos g] at lo
    linarith only [ok,lo]
  rw [Frame.low,if_neg g] at lo
  linarith only [lo,L.floorR,L.net_nn u,
    mul_le_mul_of_nonneg_left (rhoF g) (Nat.cast_nonneg q (α:=ℝ))]

theorem higher (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t) (A : Roster P q t h X a d Z)
    (all : Z ⊆ U) (V : Finset ι) (n y : ℕ) (u : ι)
    (safe : h+net P q t h X a u ≤ BidFirst.bill P u (give P q t h X a d Z U V n y u)) :
    ((q:ℝ)+1)*P.rho u ≤ BidFirst.bill P u (give P q t h X a d Z U V n y u) := by
  by_cases g : u ∈ P.G
  swap
  · rw [netF _ _ _ _ _ g] at safe
    linarith only [high,L.first_support.lower u g,rhoF g,safe]
  by_cases e : u ∈ tops P q h X a
  · exact (top_bill L bare e d Z U V n y).2
  by_cases c : u ∈ Z
  · rw [give,if_neg e,initial,if_pos c,flag,if_pos (all c),cb_bill]
    have f := L.first_support.floor L.toEvent u
    rw [← P.rho_in g,A.entitled _ c] at f
    push_cast; linarith only [f]
  have low : X u = some false := by
    rcases w : X u with _|(_|_)
    · exact (c ((A.G u g).mpr w)).elim
    · rfl
    · exact (e (Finset.mem_union.mpr (.inl ((mem_uppers _ _).mpr w)))).elim
  have bound : P.rho u ≤ h-((q:ℝ)-a) := by
    by_contra! bad
    exact e (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨g,low⟩,bad⟩)))
  rw [give,if_neg e,initial,if_neg c,if_pos g,ab_bill,CrossG.count_low g low,
    CrossG.height_low g low]
  linarith only [bound,Nat.le_ceil (h-((q:ℝ)-a))]

end Direct
end EFX.Board.Selection
