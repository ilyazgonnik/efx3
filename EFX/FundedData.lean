import EFX.TransferPromoted

noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {saved bonus q r b w y m e l : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Y : Allocation ι} {Z V : Finset ι}

/-- Numeric certificate for the F part. b is the A discount, y the first
B count, e the number of upper F positions and m the number of transfers. -/
structure Plan (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (a : ℝ) (b w y m e : ℕ) (d : ι) : Prop where
  donor : d ∉ P.G
  byle : b ≤ y
  yw : y ≤ w
  wq : w ≤ q
  room : e < (P.Gᶜ \ owners X).card
  upper : 0 < e → m = 0
  rounded : ∀ u ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho u) + P.surplus q t h u
  meets : target h b + P.surplus q t h d ≤ (y:ℝ)*P.rho d
  pays : m < (positiveG P q t h X a).card →
    (b:ℝ)-q + ell q h a + q*P.rho d ≤ (y:ℝ)*P.rho d
  high : 0 < e → (b:ℝ)+P.surplus q t h d ≤ (y:ℝ)*P.rho d
  prev : ∀ u ∉ P.G, ((y:ℝ)-1)*P.rho u ≤ b + P.surplus q t h u
  side : ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ target h (b+1) + net P q t h X a u +
    (if m = 0 then 1 else 0)
  spill : y < w → (b:ℝ) ≤ P.bidH q t h y ∧ P.bidH q t h (w-1) ≤ target h (b+1)

def active (P : Board ι) (Z V : Finset ι) := (P.Gᶜ \ Z) \ V

def funded (P : Board ι) (h : ℝ) (Z V : Finset ι) (d : ι) (Y : Allocation ι)
    (b y : ℕ) (u : ι) :=
  if u ∈ P.G then Y u else if u ∈ Z then triple 0 1 2 1 0 1 else
    if u = d then ab (⌈h⌉₊-b) y else ab (⌈h⌉₊ + flag V u) 0

def shape (h : ℝ) (b y s : ℕ) (x : Bundle) :=
  (∃ z ≤ y+s, x = ab (⌈h⌉₊-b) z) ∨ (∃ z ≤ s, x = ab ⌈h⌉₊ z)

structure Ready (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (a : ℝ) (saved bonus b w y m e : ℕ) (d : ι)
    (Z V : Finset ι) (Y : Allocation ι) : Prop extends P.Event q t h X i j r,
      Plan P q t h X a b w y (m+bonus) e d where
  layerG : Adjusted P q t h X a saved bonus m Y
  support : Support P q t h X a
  roster : Roster P q t h X a d Z
  sub : V ⊆ (P.Gᶜ \ Z).erase d
  card : V.card = e

namespace Ready
variable (A : Ready P q t h X i j r a saved bonus b w y m e d Z V Y)
include A

theorem depth : b ≤ ⌈h⌉₊ := A.byle.trans (A.yw.trans (A.wq.trans (ceilQ A.toEvent)))

theorem notV (u : ι) (v : u ∈ V) : u ≠ d ∧ u ∉ P.G ∧ u ∉ Z := by
  obtain ⟨ne,k⟩ := Finset.mem_erase.mp (A.sub v)
  obtain ⟨o,n⟩ := Finset.mem_sdiff.mp k
  exact ⟨ne, Finset.mem_compl.mp o,n⟩

theorem live : d ∈ active P Z V :=
  Finset.mem_sdiff.mpr ⟨A.roster.pos,fun v => (A.notV _ v).1 rfl⟩

theorem active_shape (f : u ∈ active P Z V) :
    shape h b y 0 (funded P h Z V d Y b y u) := by
  obtain ⟨g,nv⟩ := Finset.mem_sdiff.mp f
  obtain ⟨o,nz⟩ := Finset.mem_sdiff.mp g
  rw [funded,if_neg (Finset.mem_compl.mp o),if_neg nz]
  split
  · exact Or.inl ⟨y,by omega,rfl⟩
  · exact Or.inr ⟨0,le_rfl,by simp [flag,nv]⟩

end Ready
end EFX.Board.Selection
