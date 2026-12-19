import EFX.DiscountPrice

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

def Slot.level (q : ℕ) (s : Slot) := s.cost + (⌈(q : ℝ)-s.cost⌉₊ : ℝ)
def Slot.normal (q : ℕ) (s : Slot) := (q : ℝ) ≤ s.cost ∨ s = ⟨0,0⟩
def bareMixed (r : ℕ) (m : ℝ) : Slot := ⟨parcel r 1,m⟩

theorem Slot.level_ge (q : ℕ) (s : Slot) : (q : ℝ) ≤ s.level q := by
  unfold level; linarith only [Nat.le_ceil ((q : ℝ)-s.cost)]

theorem Slot.level_base (q : ℕ) :
    Slot.level q ⟨parcel q 1,q⟩ = (q : ℝ) := by simp [level]

section
omit [DecidableEq ι]

theorem Slot.present (q : ℕ) (s : Slot) (b : Good) (hb : b = 0 ∨ 0 < s.load q b) :
    b = 0 ∨ 0 < s.goods b := by
  by_cases e : b = 0
  · exact Or.inl e
  right
  simpa [Slot.load,parcel,Ne.symm e] using hb.resolve_left e

theorem Supported.bill {s : Slot} (H : P.Supported q t h i s) :
    value (P.v i) (s.load q) = (s.level q + P.surplus q t h i)*P.v i 0 := by
  rw [Slot.load,value_add,H.own,value_parcel,Slot.level]; ring

theorem Supported.ceiling {s : Slot} (H : P.Supported q t h i s)
    (b : ι) (p : Good) (hp : p = 0 ∨ 0 < s.load q p) :
    value (P.v b) (s.load q) + P.v b 0 ≤ (s.level q + P.surplus q t h b)*P.v b 0 + P.v b p := by
  rw [Slot.load,value_add,value_parcel,Slot.level]
  linarith only [H.ask b p (Slot.present q s p hp)]

theorem Supported.paid {s : Slot} (H : P.Supported q t h i s)
    (u : s.normal q) (b : ι) (p : Good) (hp : 0 < s.load q p) :
    value (P.v b) (erase (s.load q) p) ≤ (q : ℝ)*big P.v 0 1 b := by
  rcases u with u|rfl
  · have e : s.load q = s.goods := by simp [Slot.load,Nat.ceil_eq_zero.mpr (sub_nonpos.mpr u)]
    rw [e] at hp ⊢
    exact H.base b p hp
  rw [load_out] at hp ⊢
  have le : value (P.v b) (parcel q 0) ≤ (q : ℝ)*big P.v 0 1 b := by
    rw [value_parcel]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
  linarith only [P.pos b p,le,value_erase (P.v b) _ p hp]

theorem mixed_ceiling {u : ℕ} {x : ℝ} (pos : 0 < u) (b : ι) (p : Good)
    (hp : p = 0 ∨ 0 < (bareMixed u x).load q p) :
    value (P.v b) ((bareMixed u x).load q) + P.v b 0 ≤
      (((u : ℝ)-1)*P.rho b + P.R b + (⌈(q : ℝ)-x⌉₊ : ℝ))*P.v b 0 + P.v b p := by
  have le := P.payB b pos p (Slot.present q _ p hp)
  unfold bareMixed Slot.load
  simp only [value_add,value_parcel _ _ 0]
  linarith only [le]

end

theorem Book.shapes (H : P.Book q t h X r) (b : ι) : (P.entries q t h X b).normal q := by
  cases e : X b with
  | none => exact Or.inl (by simpa [entries,e,standard] using H.base_le)
  | some z =>
    by_cases g : b ∈ P.G
    · left
      cases z <;> simp [entries,e,standard,g]
      linarith only [H.premium]
    exact Or.inr (by simp [entries,e,standard,g])

variable {Y : ι → Slot}
namespace Vacant
variable (L : P.Vacant q t h X j w r Y)
include L

theorem shapes (H : P.Book q t h X r) (b : ι) (ne : b ≠ w) : (Y b).normal q := by
  rcases L.source b ne with e|⟨_,_,e⟩
  · rw [e]; exact H.shapes b
  rw [e]; left; dsimp; linarith only [H.premium]

theorem lower (b : ι) (ne : b ≠ w) (g : P.lowerRole X b) :
    Y b = ⟨parcel q 1,q⟩ := by
  rcases L.source b ne with e|⟨v,_,_⟩
  · simp [e,entries,g.2,standard,g.1]
  rw [g.2] at v
  contradiction

end Vacant
end EFX.Board
