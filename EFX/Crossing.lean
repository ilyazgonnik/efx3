import Std

/-!
# Integer crossings of the F bid

This module verifies the numerical part of the layer selection and the two
crossings in Sections 3–5 of MASTER. Values are integers in a common unit.
The numbers of items and positions use signed integers because A deficits
can be negative. Theorems about a path or a group require no size bound.

The outputs below are **arithmetic certificates** for the constructions.
They do not assert that the corresponding physical positions satisfy EFX.
-/

namespace EFX.Crossing

/-- An increasing bid whose marginal value lies strictly between zero and
the common A value. The parameter delta represents rounding slack at C. -/
structure Bid where
  unit : Int
  delta : Int
  H : Int → Int
  positive : 0 < delta
  small : delta < unit
  origin : H 0 = 0
  growth : ∀ z, 0 ≤ z → H z < H (z + 1) ∧ H (z + 1) < H z + unit

/-- A bid may be certified by affine rows and witnesses attaining the
maximum. There is no uniqueness or cardinality requirement on the rows. -/
structure Envelope (ι : Type) (unit : Int) (H : Int → Int) where
  rho : ι → Int
  surplus : ι → Int
  slope : ∀ i, 0 < rho i ∧ rho i < unit
  nonneg : ∀ i, 0 ≤ surplus i
  ordinary : ∃ i, surplus i = 0
  bound : ∀ z, 0 ≤ z → ∀ i, z * rho i - surplus i ≤ H z
  attained : ∀ z, 0 ≤ z → ∃ i, H z = z * rho i - surplus i

section Affine

variable {ι : Type} {U : Int} {H : Int → Int} (E : Envelope ι U H)
include E

theorem Envelope.zero : H 0 = 0 := by
  obtain ⟨i, hi⟩ := E.ordinary
  obtain ⟨j, hj⟩ := E.attained 0 (by omega)
  have hb := E.bound 0 (by omega) i
  have hn := E.nonneg j
  rw [Int.zero_mul] at hj hb
  omega

theorem Envelope.increments (z : Int) (hz : 0 ≤ z) :
    H z < H (z + 1) ∧ H (z + 1) < H z + U := by
  obtain ⟨i, hi⟩ := E.attained z hz
  obtain ⟨j, hj⟩ := E.attained (z+1) (by omega)
  have bi := E.bound (z+1) (by omega) i
  have bj := E.bound z hz j
  have si := E.slope i
  have sj := E.slope j
  rw [Int.add_mul, Int.one_mul] at bi hj
  omega

/-- The same row can be used to bound the bid at two later arguments. -/
theorem Envelope.superadditive (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    H x + H y ≤ H (x + y) := by
  obtain ⟨i, hi⟩ := E.attained x hx
  obtain ⟨j, hj⟩ := E.attained y hy
  rcases Int.le_total (E.rho i) (E.rho j) with h | h
  · have hl := Int.mul_le_mul_of_nonneg_left h hx
    have hu := E.bound (x+y) (by omega) j
    have hs := E.nonneg i
    rw [Int.add_mul] at hu
    omega
  · have hl := Int.mul_le_mul_of_nonneg_left h hy
    have hu := E.bound (x+y) (by omega) i
    have hs := E.nonneg j
    rw [Int.add_mul] at hu
    omega

def Envelope.toBid (delta : Int) (pos : 0 < delta) (small : delta < U) : Bid :=
  ⟨U, delta, H, pos, small, E.zero, E.increments⟩

end Affine

namespace Bid

variable (B : Bid)

/-- Rounded number of A copies replaced by the bid at z B copies. -/
def D (z : Int) : Int := (B.H z + B.delta) / B.unit

theorem unit_pos : 0 < B.unit := by
  have := B.positive
  have := B.small
  omega

@[simp] theorem depth_zero : B.D 0 = 0 := by
  unfold D
  rw [B.origin, Int.zero_add]
  exact Int.ediv_eq_zero_of_lt (by have := B.positive; omega) B.small

theorem reaches {z n : Int} : n ≤ B.D z ↔ n * B.unit ≤ B.H z + B.delta :=
  Int.le_ediv_iff_mul_le B.unit_pos

theorem below {z n : Int} : B.D z < n ↔ B.H z + B.delta < n * B.unit :=
  Int.ediv_lt_iff_lt_mul B.unit_pos

theorem floor_bounds (z : Int) :
    B.D z * B.unit ≤ B.H z + B.delta ∧
    B.H z + B.delta < B.D z * B.unit + B.unit := by
  constructor
  · exact B.reaches.mp (by omega)
  · have h := B.below.mp (show B.D z < B.D z + 1 by omega)
    rwa [Int.add_mul, Int.one_mul] at h

theorem depth_step (z : Int) (hz : 0 ≤ z) :
    B.D z ≤ B.D (z+1) ∧ B.D (z+1) ≤ B.D z + 1 := by
  have g := B.growth z hz
  have h := B.floor_bounds z
  constructor
  · exact B.reaches.mpr (by omega)
  · have upper : B.D (z+1) < B.D z + 1 + 1 := by
      apply B.below.mpr
      rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.one_mul]
      omega
    omega

/-- Telescoping the local inequalities is enough even when the bidder
changes at every step. -/
theorem interval {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) :
    B.D x ≤ B.D y ∧ B.D y ≤ B.D x + (y - x) ∧
    B.H x ≤ B.H y ∧ B.H y ≤ B.H x + (y - x) * B.unit := by
  suffices hall : ∀ n : Nat,
      B.D x ≤ B.D (x+n) ∧ B.D (x+n) ≤ B.D x + n ∧
      B.H x ≤ B.H (x+n) ∧ B.H (x+n) ≤ B.H x + n * B.unit by
    have h := hall (y-x).toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ y-x), show x+(y-x) = y by omega] at h
    exact h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hg := B.growth (x+n) (by omega)
    have hd := B.depth_step (x+n) (by omega)
    rw [Int.natCast_succ, ← Int.add_assoc x, Int.add_mul, Int.one_mul]
    omega

theorem depth_bounds {z : Int} (hz : 0 ≤ z) : 0 ≤ B.D z ∧ B.D z ≤ z := by
  have h := B.interval (x:=0) (by omega) hz
  rw [B.depth_zero] at h
  omega

theorem strict_growth {x y : Int} (hx : 0 ≤ x) (hxy : x < y) :
    B.H x < B.H y ∧ B.H y < B.H x + (y - x) * B.unit := by
  have h := B.interval (x:=x+1) (y:=y) (by omega) (by omega)
  have g := B.growth x hx
  rw [show y - (x+1) = (y-x)-1 by omega, Int.sub_mul, Int.one_mul] at h
  omega

end Bid


/-- An integer path can jump up by any amount. Only its downward steps
are restricted. -/
theorem exact_crossing (T : Nat → Int) (N : Nat) (target : Int)
    (start : target ≤ T 0) (finish : T N ≤ target)
    (step : ∀ i, i < N → T i ≤ T (i+1) + 1) :
    ∃ i, i ≤ N ∧ T i = target := by
  induction N with
  | zero => exact ⟨0, by omega, by omega⟩
  | succ n ih =>
    by_cases hn : T n ≤ target
    · obtain ⟨i, hi, eq⟩ := ih hn (fun l hl => step l (by omega))
      exact ⟨i, by omega, eq⟩
    · have h := step n (by omega)
      exact ⟨n+1, by omega, by omega⟩

/-- A finite interval contains a last admissible integer even if its
admissible points are not connected. -/
theorem last_bounded (P : Nat → Prop) (base : P 0) (N : Nat) :
    ∃ i, i ≤ N ∧ P i ∧ ∀ j, j ≤ N → P j → j ≤ i := by
  induction N with
  | zero => exact ⟨0, by omega, base, by intros; omega⟩
  | succ n ih =>
    by_cases hn : P (n+1)
    · exact ⟨n+1, by omega, hn, by intros; omega⟩
    · obtain ⟨i, hi, pi, hlast⟩ := ih
      refine ⟨i, by omega, pi, ?_⟩
      intro j hj pj
      have ne : j ≠ n+1 := fun e => hn (e ▸ pj)
      exact hlast j (by omega) pj

namespace Bid

variable (B : Bid)

/-- A first positive bid crossing. Zero is permitted as the target, but
the position receiving goods is required to contain at least one B. -/
theorem first_positive {threshold r : Int} (hr : 0 < r)
    (ht : 0 ≤ threshold) (endpt : threshold ≤ B.H r) :
    ∃ y, 1 ≤ y ∧ y ≤ r ∧ B.H (y-1) ≤ threshold ∧ threshold ≤ B.H y ∧
      ∀ z, 0 < z → z < y → B.H z < threshold := by
  by_cases eq : threshold = 0
  · have hz := B.growth 0 (by omega)
    rw [B.origin, Int.zero_add] at hz
    exact ⟨1, by omega, by omega, by rw [show (1:Int)-1=0 by omega, B.origin]; omega,
      by omega, by intros; omega⟩
  let P' : Nat → Prop := fun i => (i : Int) < r ∧ B.H i < threshold
  have q0 : P' 0 := by
    simp only [P', Int.natCast_zero, B.origin]
    omega
  obtain ⟨i, _, pi, hlast⟩ := last_bounded P' q0 r.toNat
  change (i : Int) < r ∧ B.H i < threshold at pi
  refine ⟨(i:Int)+1, by omega, by omega, ?_, ?_, ?_⟩
  · rw [show (i:Int)+1-1 = (i:Int) by omega]
    omega
  · by_cases heq : (i:Int)+1 = r
    · rwa [heq]
    · by_cases h : threshold ≤ B.H (i+1)
      · exact h
      · have hp : P' (i+1) := by
          simp only [P', Int.natCast_succ]
          omega
        have := hlast (i+1) (by omega) hp
        omega
  · intro z hz hzi
    have hu := B.interval (x:=z) (y:=i) (by omega) (by omega)
    omega

/-- A minimal first crossing uses between n and r B copies. At this point
the depth equals n exactly, including at a change of maximizing row. -/
theorem first_rise {n r : Int} (hr : 0 < r)
    (hn : 0 < n) (affordable : n ≤ B.D r) :
    ∃ y, n ≤ y ∧ y ≤ r ∧ B.D (y-1) = n-1 ∧ B.D y = n ∧
      B.H (y-1) < n * B.unit - B.delta ∧
      n * B.unit - B.delta ≤ B.H y := by
  have hnU := Int.mul_le_mul_of_nonneg_right (show 1 ≤ n by omega)
    (show 0 ≤ B.unit by have := B.unit_pos; omega)
  rw [Int.one_mul] at hnU
  have hδ := B.small
  have ha := B.reaches.mp affordable
  obtain ⟨y, hy, hw, _, reach, minimal⟩ := B.first_positive
    (threshold:=n * B.unit - B.delta) hr (by omega) (by omega)
  have prev : B.H (y-1) < n * B.unit - B.delta := by
    by_cases h : y = 1
    · rw [show y-1=0 by omega, B.origin]
      omega
    · exact minimal (y-1) (by omega) (by omega)
  have hl : B.D (y-1) < n := B.below.mpr (by omega)
  have hu : n ≤ B.D y := B.reaches.mpr (by omega)
  have hd := B.interval (x:=y-1) (y:=y) (by omega) (by omega)
  have hbound := B.depth_bounds (z:=y) (by omega)
  exact ⟨y, by omega, hw, by omega, by omega, prev, reach⟩

/-- A shift sets aside j complete layers of A for F and B for G. -/
def available (r₀ n₀ f g : Int) (j : Nat) : Prop :=
  0 < r₀ - j*g ∧ n₀ + j*f ≤ B.D (r₀ - j*g)

theorem last_shift {r₀ n₀ f g : Int} (hr : 0 < r₀)
    (hg : 1 ≤ g) (base : n₀ ≤ B.D r₀) :
    ∃ j, B.available r₀ n₀ f g j ∧
      (∀ l, B.available r₀ n₀ f g l → l ≤ j) ∧
      ¬ B.available r₀ n₀ f g (j+1) := by
  have h0 : B.available r₀ n₀ f g 0 := by simpa [available] using And.intro hr base
  obtain ⟨j, _, ok, maxj⟩ := last_bounded _ h0 r₀.toNat
  have hall : ∀ l, B.available r₀ n₀ f g l → l ≤ j := by
    intro l hl
    have h := Int.mul_le_mul_of_nonneg_left hg (show 0 ≤ (l:Int) by omega)
    rw [Int.mul_one] at h
    exact maxj l (by have h' := hl.1; omega) hl
  exact ⟨j, ok, hall, fun bad => by have := hall (j+1) bad; omega⟩

/-- Arithmetic form of (3) at a maximal shift. -/
theorem last_state {r₀ n₀ f g : Int} {j : Nat} (ok : B.available r₀ n₀ f g j)
    (stop : ¬ B.available r₀ n₀ f g (j+1)) :
    let r := r₀ - j*g
    let n := n₀ + j*f
    0 < r ∧ n ≤ B.D r ∧ (r ≤ g ∨ B.D (r-g) < n+f) := by
  unfold available at ok stop
  rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_mul, Int.one_mul,
      show r₀ - ((j:Int)*g + g) = r₀ - j*g - g by omega] at stop
  dsimp
  omega

end Bid


namespace Bid

variable (B : Bid)

/-- A second crossing as in (7). The symbol L counts the low ordinary
positions other than the designated position. -/
structure Second (r n s b L : Int) : Prop where
  r_pos : 0 < r
  b_nonneg : 0 ≤ b
  low : 1 ≤ L
  room : L ≤ s-1
  budget : n = b+1+L
  left : (b+1) * B.unit - B.delta < B.H (r-1)
  right : B.H (r-1) < (b+1) * B.unit

variable {B} {r n s b L : Int}

theorem Second.depth (S : B.Second r n s b L) : B.D (r-1) = b+1 := by
  have hl : b+1 ≤ B.D (r-1) :=
    B.reaches.mpr (by have := S.left; omega)
  have hu : B.D (r-1) < b+1+1 := by
    apply B.below.mpr
    rw [Int.add_mul, Int.one_mul]
    have := S.right
    have := B.small
    omega
  omega

/-- A least positive physical B count. The positive convention is required
when b is zero. -/
structure Designated (B : Bid) (r b y : Int) : Prop where
  enough : b+1 ≤ y
  fits : y ≤ r-1
  deletion : B.H (y-1) ≤ b * B.unit
  payment : b * B.unit ≤ B.H y

theorem Second.choose (S : B.Second r n s b L) :
    ∃ y, Designated B r b y := by
  have hδ := B.small
  have hpos := B.unit_pos
  have h₁ := S.left
  rw [Int.add_mul, Int.one_mul] at h₁
  have hb := Int.mul_le_mul_of_nonneg_right S.b_nonneg (show 0 ≤ B.unit by omega)
  rw [Int.zero_mul] at hb
  have hr : 0 < r-1 := by
    have hr₀ := S.r_pos
    by_cases hn : r-1=0
    · rw [hn, B.origin] at h₁
      omega
    · omega
  obtain ⟨y, hy, hw, prev, curr, _⟩ := B.first_positive
    (threshold:=b*B.unit) hr hb (by omega)
  have hg := B.strict_growth (x:=0) (y:=y) (by omega) (by omega)
  rw [B.origin, Int.sub_zero] at hg
  have hby := Int.lt_of_mul_lt_mul_right
    (show b*B.unit < y*B.unit by omega) (show 0 ≤ B.unit by omega)
  exact ⟨y, by omega, hw, prev, curr⟩

theorem Designated.depth {y : Int} (Y : Designated B r b y) : b ≤ B.D y :=
  B.reaches.mpr (by have := B.positive; have := Y.payment; omega)

theorem Second.long {y k : Int} (S : B.Second r n s b L)
    (Y : Designated B r b y) (rem : L+k < r-y) :
    n+k < r := by
  have := S.budget
  have := Y.enough
  omega

/-- In (8), the coarse estimate is sharpened by using the remaining
supply a second time. This establishes p ≤ L even when t is large. -/
theorem Second.failed_bounds {y h k t d : Int} (S : B.Second r n s b L)
    (Y : Designated B r b y) (hk : h ≤ k)
    (ht : 1 ≤ t) (ht' : t ≤ r) (hd : 2 ≤ d)
    (rem : L+k < r-y) (failed : t*d + B.D (r-t) < n+h) :
    let p := t*d-h
    p-L ≤ t-2 ∧ t+2 ≤ L+h ∧ y < r-t ∧
      b ≤ B.D (r-t) ∧ p ≤ L := by
  have hs := S.depth
  have hn := S.budget
  have drop := B.interval (x:=r-t) (y:=r-1) (by omega) (by omega)
  have lower := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ t by omega)
  have yp : 0 ≤ y := by have := S.b_nonneg; have := Y.enough; omega
  have hgap : y < r-t := by omega
  have hby := Y.depth
  have hmon := B.interval (x:=y) (y:=r-t) yp (by omega)
  dsimp
  omega

/-- The number p of converted low positions and the h companions use
exactly the A released by promotion. The lower bound on unspent B is
strict, so this also covers p = 0. -/
theorem Second.repair_payment {y h K t d stock : Int} (S : B.Second r n s b L)
    (Y : Designated B r b y) (hK : 0 ≤ K)
    (ht : 1 ≤ t) (ht' : t ≤ r) (hd : 2 ≤ d)
    (rem : L+(h+K) < r-y) (failed : t*d + B.D (r-t) < n+h)
    (repair : h ≤ t*d) (spare : h+K < stock) :
    ∃ p, p = t*d-h ∧ 0 ≤ p ∧ p ≤ L ∧ p+h = t*d ∧
      K+1+t*d ≤ stock+p ∧ K+t ≤ stock+p := by
  have hb := S.failed_bounds Y (show h ≤ h+K by omega) ht ht' hd rem failed
  have htd := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ t by omega)
  exact ⟨t*d-h, rfl, by omega, by omega, by omega, by omega, by omega⟩

/-- If some low positions are occupied by positive-surplus agents, the
number of zero-surplus C occupants suffices to supply the balance. -/
theorem repair_exchange_count {L h p positiveLow positiveC : Int}
    (hp : 0 ≤ p) (fit : p ≤ L) (hL : 0 ≤ positiveLow) (hl : positiveLow ≤ L)
    (joint : positiveLow + positiveC ≤ h) :
    ∃ direct swap, 0 ≤ direct ∧ direct ≤ L-positiveLow ∧
      0 ≤ swap ∧ swap ≤ positiveLow ∧ swap ≤ h-positiveC ∧ direct+swap = p := by
  exact ⟨min p (L-positiveLow), p - min p (L-positiveLow), by omega, by omega,
    by omega, by omega, by omega, by omega⟩

end Bid


namespace Bid

variable (B : Bid)

/-- The first crossing on the least possible number of B copies. -/
structure Rise (r n y : Int) : Prop where
  positive : 0 < n
  lower : n ≤ y
  upper : y ≤ r
  prev : B.D (y-1) = n-1
  depth : B.D y = n
  before : B.H (y-1) < n * B.unit - B.delta
  payment : n * B.unit - B.delta ≤ B.H y

theorem choose_rise {r n : Int} (hr : 0 < r) (hn : 0 < n) (ha : n ≤ B.D r) :
    ∃ y, B.Rise r n y := by
  obtain ⟨y, h₁, h₂, h₃, h₄, h₅, h₆⟩ := B.first_rise hr hn ha
  exact ⟨y, hn, h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- The quantity P of (4). -/
def P (r n h g : Int) := n + h - B.D (r-g)

/-- Data after the tests for a direct crossing and a partial G layer. -/
structure Middle (r n s h g k : Int) : Prop where
  full : g < r
  funds : n ≤ B.D (r-g)
  long : 0 < n → n+k < r
  left : -s < B.P r n h g
  right : B.P r n h g ≤ h

/-- Exactly the inventory equation for a spread with d A taken off the
designated position, u high ordinary positions and a A returned by G. -/
structure Spread (w n s h d u a : Int) : Prop where
  d_nonneg : 0 ≤ d
  upper_nonneg : 0 ≤ u
  upper_fits : u ≤ s-1
  funded : n = d+a-h-u
  reaches : d * B.unit ≤ B.H w
  previous : B.H (w-1) ≤ (d+1) * B.unit - B.delta

/-- All the numerical exits from the maximal-shift test. The final
constructor is the extra shift into the second crossing. -/
inductive Primary (r n s h g k m : Int) : Prop where
  | nonpositive (enough : n ≤ 0) (oneLayer : r ≤ g)
  | direct (y : Int) (rise : B.Rise r n y) (capacity : r-y ≤ k)
  | minimal (y : Int) (rise : B.Rise r n y) (spare : 0 < r-y) (oneLayer : r-y ≤ g)
  | funded (mid : B.Middle r n s h g k) (pos : 0 ≤ B.P r n h g) (fit : B.P r n h g ≤ m)
  | many (mid : B.Middle r n s h g k) (excess : m < B.P r n h g)
  | spread (mid : B.Middle r n s h g k) (low : B.P r n h g < 0)
      (certificate : B.Spread (r-g) n s h (B.D (r-g)) (-B.P r n h g) 0)
  | spreadLower (mid : B.Middle r n s h g k) (low : B.P r n h g < 0)
      (certificate : B.Spread (r-g) n s h (B.D (r-g)-1) (-B.P r n h g - 1) 0)
  | next (mid : B.Middle r n s h g k) (low : B.P r n h g < 0)
      (second : B.Second (r-g) (n+(s+h)) s (B.D (r-g)-1) (s+B.P r n h g))
      (endpt : B.H (r-g) < B.D (r-g) * B.unit)

variable {B}

theorem Middle.split {r n s h g k m : Int} (I : B.Middle r n s h g k) :
    B.Primary r n s h g k m := by
  by_cases low : B.P r n h g < 0
  · have h₁ := I.left
    have hr := I.full
    have hd := B.depth_bounds (z:=r-g) (by omega)
    have hb := B.floor_bounds (r-g)
    have hh := B.strict_growth (x:=r-g-1) (y:=r-g) (by omega) (by omega)
    have hn := B.positive
    have hU := B.small
    by_cases paid : B.D (r-g) * B.unit ≤ B.H (r-g)
    · apply Primary.spread I low
      refine ⟨hd.1, by omega, by omega, by unfold P; omega, paid, ?_⟩
      rw [Int.add_mul, Int.one_mul]
      omega
    have hp : 1 ≤ B.D (r-g) := by
      have hv := B.strict_growth (x:=0) (y:=r-g) (by omega) (by omega)
      rw [B.origin] at hv
      by_cases dz : B.D (r-g) = 0
      · rw [dz, Int.zero_mul] at paid
        omega
      · omega
    by_cases cheap : B.H (r-g-1) ≤ B.D (r-g)*B.unit - B.delta
    · apply Primary.spreadLower I low
      refine ⟨by omega, by omega, by omega, by unfold P; omega, ?_, ?_⟩
      · rw [Int.sub_mul, Int.one_mul]
        omega
      · rw [show B.D (r-g)-1+1=B.D (r-g) by omega]
        exact cheap
    · apply Primary.next I low _ (by omega)
      refine ⟨by omega, by omega, by omega, by omega, by unfold P; omega, ?_, ?_⟩
      · rw [show B.D (r-g)-1+1=B.D (r-g) by omega]
        omega
      · rw [show B.D (r-g)-1+1=B.D (r-g) by omega]
        omega
  · by_cases fit : B.P r n h g ≤ m
    · exact Primary.funded I (by omega) fit
    · exact Primary.many I (by omega)

/-- Numerical exhaustion of Section 3. Only the stopping inequality and
the local bound on D are used. -/
theorem classify_primary {r n s h g k m : Int} (hr : 0 < r) (hk : 0 ≤ k)
    (afford : n ≤ B.D r) (stop : r ≤ g ∨ B.D (r-g) < n+(s+h)) :
    B.Primary r n s h g k m := by
  have middle (hfull : g < r) (hf : n ≤ B.D (r-g)) (hl : 0 < n → n+k < r) :
      B.Primary r n s h g k m := by
    exact Middle.split ⟨hfull, hf, hl, by unfold P; omega, by unfold P; omega⟩
  by_cases positive : 0 < n
  · obtain ⟨y, hy⟩ := B.choose_rise hr positive afford
    by_cases direct : r-y ≤ k
    · exact Primary.direct y hy direct
    by_cases partialG : r-y ≤ g
    · exact Primary.minimal y hy (by omega) partialG
    have low := hy.lower
    have hp := hy.depth
    have hm := B.interval (x:=y) (y:=r-g) (by omega) (by omega)
    exact middle (by omega) (by omega) (by omega)
  · by_cases partialG : r ≤ g
    · exact Primary.nonpositive (by omega) partialG
    · have h := B.depth_bounds (z:=r-g) (by omega)
      exact middle (by omega) (by omega) (by omega)

/-- The cap from the ordinary ladder. The two alternatives correspond to
its last endpoints, expressed in terms of the A deficit. -/
def LadderEnd (B : Bid) (r n s b : Int) : Prop :=
  n < 1+B.D (r-1) ∨
  (n ≤ b+s ∧ (b+1)*B.unit-B.delta < B.H (r-1) ∧ B.H (r-1) < (b+1)*B.unit)

theorem ladder_second {r n s b : Int} (hr : 0 < r) (hb : 0 ≤ b)
    (cap : B.LadderEnd r n s b) (no_first : B.D r < n) :
    B.Second r n s b (n-b-1) := by
  have h := B.interval (x:=r-1) (y:=r) (by omega) (by omega)
  rcases cap with hl | ⟨hc, hl, hu⟩
  · omega
  · have hi : b+1 ≤ B.D (r-1) := B.reaches.mpr (by omega)
    exact ⟨hr, hb, by omega, by omega, by omega, hl, hu⟩

/-- Choose a genuine last shift from the original stocks, or enter (7)
immediately if the first crossing is unavailable. -/
theorem choose_layer {r₀ n₀ s h g k m b : Int} (hr : 0 < r₀)
    (hg : 1 ≤ g) (hk : 0 ≤ k) (hb : 0 ≤ b) (cap : B.LadderEnd r₀ n₀ s b) :
    B.Second r₀ n₀ s b (n₀-b-1) ∨
    ∃ j, B.available r₀ n₀ (s+h) g j ∧
      (∀ l, B.available r₀ n₀ (s+h) g l → l ≤ j) ∧
      B.Primary (r₀-j*g) (n₀+j*(s+h)) s h g k m := by
  by_cases h₀ : n₀ ≤ B.D r₀
  · obtain ⟨j, ok, maxj, stop⟩ := B.last_shift (f:=s+h) hr hg h₀
    obtain ⟨hr', ha', hs'⟩ := B.last_state ok stop
    exact Or.inr ⟨j, ok, maxj, classify_primary hr' hk ha' hs'⟩
  · exact Or.inl (ladder_second hr hb cap (by omega))

end Bid


namespace Bid

variable {B : Bid} {r n s b L h k g t m d : Int}

/-- The premium path need not be monotone. A tick either changes the
saving by at most one downwards at a fixed argument, or spends one B
and preserves or increases savings. -/
structure PremiumPath (N : Nat) (save z : Nat → Int) : Prop where
  nonneg : ∀ i, i ≤ N → 0 ≤ z i
  event : ∀ i, i < N →
    (z (i+1) = z i ∧ save i ≤ save (i+1)+1) ∨
    (z (i+1) = z i-1 ∧ save i ≤ save (i+1))

theorem premium_exact {N : Nat} {save z : Nat → Int} {target : Int}
    (path : PremiumPath N save z) (start : target ≤ save 0 + B.D (z 0))
    (finish : save N + B.D (z N) ≤ target) :
    ∃ i, i ≤ N ∧ save i + B.D (z i) = target := by
  apply exact_crossing (fun i => save i + B.D (z i)) N target start finish
  intro i hi
  have hn := path.nonneg (i+1) (by omega)
  rcases path.event i hi with ⟨same, hs⟩ | ⟨down, hs⟩
  · rw [same]
    omega
  · have hm := B.interval (x:=z (i+1)) (y:=z i) hn (by omega)
    omega

/-- Section 4A. At equality the F portion can allocate one A per F holder
of C and reduce the designated ordinary height by exactly the bid depth. -/
theorem premium_crossing {N : Nat} {save z : Nat → Int}
    (path : PremiumPath N save z) (first : save 0 = t*d) (start : z 0 = r-t)
    (last : save N = m) (finish : z N = r-g)
    (eligible : n+h ≤ t*d+B.D (r-t)) (excess : m < B.P r n h g) :
    ∃ i, i ≤ N ∧ save i+B.D (z i) = n+h ∧
      0 ≤ B.D (z i) ∧ B.D (z i) ≤ z i ∧
      n = save i+B.D (z i)-h := by
  unfold P at excess
  have start' : n+h ≤ save 0 + B.D (z 0) := by rw [first, start]; exact eligible
  have finish' : save N + B.D (z N) ≤ n+h := by rw [last, finish]; omega
  obtain ⟨i, hi, eq⟩ := premium_exact path start' finish'
  have hD := B.depth_bounds (path.nonneg i hi)
  exact ⟨i, hi, eq, hD.1, hD.2, by omega⟩

/-- If the original endpoint has only the weaker G bid bound, either the
first gift leaves the depth unchanged, or its predecessor already fits. -/
theorem weak_endpoint (B : Bid) {z : Int} (hz : 1 ≤ z) :
    B.D z = B.D (z-1) ∨
    (B.D z = B.D (z-1)+1 ∧ B.H (z-1) < B.D z * B.unit - B.delta) := by
  have h := B.interval (x:=z-1) (y:=z) (by omega) (by omega)
  by_cases same : B.D z = B.D (z-1)
  · exact Or.inl same
  · have low := B.below.mp (show B.D (z-1) < B.D z by omega)
    exact Or.inr ⟨by omega, by omega⟩

/-- Forgetting the lower-price discount costs at most one argument of the
strong G inequality. Apply this at r₀-1 in the upper application. -/
theorem strong_at_smaller {rho S z : Int} (slope : B.unit ≤ rho)
    (endpoint : r*rho-S ≤ B.unit + B.H (r-1)) (hz : 0 ≤ z) (small : z < r) :
    z*rho-S ≤ B.H z := by
  have h := B.interval (x:=z) (y:=r-1) hz (by omega)
  have hmul := Int.mul_le_mul_of_nonneg_left slope (show 0 ≤ r-z by omega)
  rw [show r-1-z=r-z-1 by omega, Int.sub_mul, Int.one_mul] at h
  rw [Int.sub_mul r z rho] at hmul
  omega

/-- A literal G observer pays the designated A deletion even at the weak
endpoint, by the predecessor comparison. -/
theorem weak_deletion {rho S z M : Int}
    (endpoint : z*rho-S ≤ B.unit + B.H (z-1))
    (prev : B.H (z-1) ≤ d*B.unit-B.delta) :
    (M-d-1)*B.unit+z*rho ≤ M*B.unit-B.delta+S := by
  rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
  omega

/-- An F observer pays the restored ordinary G deletion when the
comparison with just the whole original target was certified. -/
theorem restoration {unit rho S M target j : Int}
    (slope : rho ≤ unit) (shift : 1 ≤ j)
    (whole : target ≤ M*unit+S) :
    target + (j-1)*rho ≤ (M-1+j)*unit+S := by
  have hm := Int.mul_le_mul_of_nonneg_left slope (show 0 ≤ j-1 by omega)
  rw [Int.sub_mul j 1 unit, Int.one_mul] at hm
  rw [Int.add_mul, Int.sub_mul M 1 unit, Int.one_mul]
  omega

/-- If the path test fails in the first crossing, the F population
holding C alone is larger than the A released by all t promotions. -/
theorem Middle.failure (I : B.Middle r n s h g k) (ht : t ≤ g)
    (failed : t*d+B.D (r-t) < n+h) : t*d < h := by
  have hr := I.full
  have hf := I.funds
  have hm := B.interval (x:=r-g) (y:=r-t) (by omega) (by omega)
  omega

/-- Numerical transfer with a final whole G layer. Every bare F holder
of C is allowed only if all surviving lower positions have transferred. -/
theorem short_transfer {w : Int} (hw : 0 ≤ w) (ht : w ≤ t) (hm : t ≤ m)
    (hd : 0 ≤ d) (hh : 0 ≤ h) (hr : t ≤ r)
    (failed : t*d+B.D (r-t) < n+h) (fit : n-w*d ≤ m-w) :
    ∃ a companions, a = min (m-w) (n-w*d+h) ∧
      0 ≤ a ∧ a ≤ m-w ∧ 0 ≤ companions ∧ companions ≤ h ∧
      0 ≤ w*d ∧ w*d+a = n+companions ∧ (companions < h → a = m-w) := by
  have hmul := Int.mul_le_mul_of_nonneg_right ht hd
  have hn := Int.mul_le_mul_of_nonneg_right hw hd
  rw [Int.zero_mul] at hn
  have hD := B.depth_bounds (z:=r-t) (by omega)
  let a := min (m-w) (n-w*d+h)
  refine ⟨a, a-(n-w*d), rfl, ?_⟩
  dsimp [a]
  omega

theorem Middle.short_fit (I : B.Middle r n s h g k) (ht : r-g ≤ t) (hm : t ≤ m)
    (hd : 1 ≤ d) :
    n-(r-g)*d ≤ 0 ∧ n-(r-g)*d ≤ m-(r-g) := by
  have hr := I.full
  have hf := I.funds
  have hmul := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ r-g by omega)
  rw [Int.mul_one] at hmul
  have hD := B.depth_bounds (z:=r-g) (by omega)
  omega

/-- With more B than one layer after promotion the reduced P is positive.
In the first crossing the new A shortfall is still covered by D. -/
theorem promoted_full (hg : 0 ≤ g) (ht : 0 ≤ t) (hd : 1 ≤ d)
    (long : t < r-g) (failed : t*d+B.D (r-t) < n+h) :
    g < r-t ∧ 0 < B.P (r-t) (n-t*d) h g ∧
      (n ≤ B.D (r-g) → n-t*d ≤ B.D (r-t-g)) := by
  have h₁ := B.interval (x:=r-t-g) (y:=r-t) (by omega) (by omega)
  have h₂ := B.interval (x:=r-t-g) (y:=r-g) (by omega) (by omega)
  have hmul := Int.mul_le_mul_of_nonneg_left hd ht
  rw [Int.mul_one] at hmul
  unfold P
  omega

end Bid


namespace Bid

variable {B : Bid} {r n s b L h g t m e K y d : Int}

/-- With insufficient funded positions, a long remainder forces enough
low F positions for the final borrowing operation. This also applies
after promotion with the reduced values of m, L and r. -/
theorem final_capacity (hg : g = m+e+K) (hr : g < r)
    (hn : n = b+1+L) (hy : 0 ≤ y) (hd : b ≤ B.D y)
    (unfunded : m < B.P r n h g) :
    r-y ≤ L+(h+K)+e ∨ m ≤ L+h := by
  unfold P at unfunded
  rcases Int.le_total y (r-g) with h₁ | h₂
  · have hstep := B.interval hy h₁
    omega
  · have hstep := B.interval (x:=r-g) (y:=y) (by omega) h₂
    omega

/-- The numerical alternatives after promotion. Here e includes the
newly promoted positions, and L is measured after the A release. -/
inductive Promoted (B : Bid) (r n h g m e K b L y : Int) : Prop where
  | funded (available : 0 < B.P r n h g) (fit : B.P r n h g ≤ m)
  | second (low : 1 ≤ L) (long : L+(h+K) < r-y)
      (capacity : r-y ≤ L+(h+K)+e ∨ m ≤ L+h)
  | many (low : L ≤ 0) (excess : m < B.P r n h g)
      (fit : B.P r n h g ≤ h) (affordable : n ≤ B.D (r-g))
  | direct (low : L ≤ 0) (z : Int) (rise : B.Rise r n z) (fit : r-z ≤ h+K+e)
  | all (exact : L = 0) (cost : n = b+1) (pay : b*B.unit ≤ B.H r)
      (del : B.H r < (b+1)*B.unit-B.delta)

theorem classify_promoted (hg : g = m+e+K) (hg₀ : 0 ≤ g) (hr : g < r)
    (hn : n = b+1+L) (hy : 0 ≤ y) (hρ : b*B.unit ≤ B.H y) (hy' : y < r)
    (hdepth : b ≤ B.D y) (hlong : L+(h+K) < r-y)
    (excess : 0 < B.P r n h g) : Promoted B r n h g m e K b L y := by
  by_cases fits : B.P r n h g ≤ m
  · exact Promoted.funded excess fits
  have unfunded : m < B.P r n h g := by omega
  by_cases side : 1 ≤ L
  · exact Promoted.second side hlong (final_capacity hg hr hn hy hdepth unfunded)
  by_cases many : n ≤ B.D (r-g)
  · exact Promoted.many (by omega) unfunded (by unfold P; omega) many
  have nonneg := B.depth_bounds (z:=r-g) (by omega)
  by_cases direct : n ≤ B.D r
  · obtain ⟨z, rise⟩ := B.choose_rise (by omega : 0 < r) (by omega) direct
    have hz := rise.depth
    have hw : r-g < z := by
      by_cases hz' : z ≤ r-g
      · have hz₀ := rise.lower
        have hint := B.interval (x:=z) (y:=r-g) (by omega) hz'
        omega
      · omega
    have hint := B.interval (x:=r-g) (y:=z) (by omega) (by omega)
    unfold P at unfunded
    exact Promoted.direct (by omega) z rise (by omega)
  · have hint := B.interval (x:=y) (y:=r) hy (by omega)
    have hu := B.below.mp (show B.D r < b+1 by omega)
    exact Promoted.all (by omega) (by omega) (by omega) (by omega)

/-- A failed premium test allows the numerical classification after
simultaneous promotion. The later layer estimates use t*d < h as well. -/
theorem Second.promote (S : B.Second r n s b L) (Y : Designated B r b y)
    (hg : g = m+e+K) (hg₀ : 0 ≤ g) (hK : 0 ≤ K)
    (ht : 1 ≤ t) (hd : 2 ≤ d) (long : t < r-g)
    (rem : L+(h+K) < r-y) (failed : t*d+B.D (r-t) < n+h) :
    Promoted B (r-t) (n-t*d) h g (m-t) (e+t) K b (L-t*d) y := by
  have hn := S.budget
  have hp := S.b_nonneg
  have y₀ := Y.enough
  have htd := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ t by omega)
  have ht' := S.failed_bounds Y (show h ≤ h+K by omega) ht (by omega) hd rem failed
  obtain ⟨hr, hP, _⟩ := promoted_full (g:=g) hg₀ (by omega : 0 ≤ t)
      (by omega : 1 ≤ d) long failed
  exact classify_promoted (by omega) hg₀ hr (by omega) (by omega) Y.payment
      (by omega) Y.depth (by omega) hP

/-- The replacement proof can be invoked at a short supply whenever h
exceeds the release and the ordinary premium price is insufficient. -/
theorem replacement_capacity (hn : 0 ≤ n) (ht : 1 ≤ t) (hd : 2 ≤ d)
    (deficit : t*d < h) (long : n+(h+K) < r) (short : r < n+e+K) :
    K < r-t ∧ r-t ≤ (h+K)+(e+t)+(n-t*d) ∧
      r ≤ h+K+e+n-t*(d-2) := by
  have htd := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ t by omega)
  rw [Int.mul_sub]
  omega

/-- This is the arithmetic check for the cutoff in Section 5B just before
calling the replacement proof. -/
theorem too_many_for_last (hg : g = m+e+K) (full : g < r) (hd : 2 ≤ d)
    (overflow : m-(r-g) < n-(r-g)*d) :
    m+(r-g) < n ∧ r < n+e+K := by
  have hmul := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ r-g by omega)
  omega

end Bid


namespace Bid

variable {B : Bid} {r n s b L h g t m e K y d R₀ : Int}

/-- Parameters of the unready G population. R₀ is the count of early
premium recipients. -/
structure PromotionData (m g t d R₀ : Int) : Prop where
  positive : 1 ≤ t
  lower : t ≤ m
  height : 2 ≤ d
  threshold : t ≤ R₀
  population : R₀ ≤ g

/-- Exact allocation of the transfers in the last full G layer. -/
def LastPayment (r n h g m d : Int) : Prop :=
  let w := r-g
  ∃ a companions, a = min (m-w) (n-w*d+h) ∧
    0 ≤ a ∧ a ≤ m-w ∧ 0 ≤ companions ∧ companions ≤ h ∧
    0 ≤ w*d ∧ w*d+a = n+companions ∧ (companions < h → a = m-w)

/-- The excess-P branch of the primary crossing. -/
inductive ExcessExit (B : Bid) (ready : Prop) (r n h g m t d : Int) : Prop where
  | prepared (ok : ready) (fit : B.P r n h g ≤ h) (enough : n ≤ B.D (r-g))
  | path (crosses : n+h ≤ t*d+B.D (r-t)) (endpt : m+B.D (r-g) < n+h)
  | last (tooFew : r-g ≤ t) (release : t*d < h) (paid : LastPayment r n h g m d)
  | promoted (many : t < r-g) (release : t*d < h)
      (new_p : 0 < B.P (r-t) (n-t*d) h g)
      (enough : n-t*d ≤ B.D (r-t-g))
      (funded_or_many : B.P (r-t) (n-t*d) h g ≤ m-t ∨
        (m-t < B.P (r-t) (n-t*d) h g ∧ B.P (r-t) (n-t*d) h g ≤ h))

theorem Middle.excess_exit {ready : Prop} (I : B.Middle r n s h g (h+K))
    (excess : m < B.P r n h g) (hh : 0 ≤ h)
    (data : ready ∨ PromotionData m g t d R₀) :
    ExcessExit B ready r n h g m t d := by
  rcases data with ok | data
  · exact ExcessExit.prepared ok I.right I.funds
  have hg := I.full
  have ht := data.positive
  have hm := data.lower
  have hd := data.height
  have ht' := data.threshold
  have ht'' := data.population
  by_cases path : n+h ≤ t*d+B.D (r-t)
  · exact ExcessExit.path path (by unfold P at excess; omega)
  have failed : t*d+B.D (r-t) < n+h := by omega
  have release := I.failure (by omega) failed
  by_cases short : r-g ≤ t
  · have fit := I.short_fit short hm (by omega : 1 ≤ d)
    exact ExcessExit.last short release (short_transfer (by omega) short hm
      (by omega) hh (by omega) failed fit.2)
  · have h' := promoted_full (by omega : 0 ≤ g) (by omega : 0 ≤ t)
        (by omega : 1 ≤ d) (by omega : t < r-g) failed
    have enough := h'.2.2 I.funds
    exact ExcessExit.promoted (by omega) release h'.2.1 enough (by unfold P; omega)

/-- Numerical exits of the second crossing. The early premium and
replacement alternatives are kept separate because their physical
constructions have different hypotheses. -/
inductive Secondary (B : Bid) (ready : Prop) (r n h g m e K t d R₀ b L y : Int) : Prop where
  | short (capacity : r-y ≤ L+(h+K))
  | price (oneLayer : r ≤ g) (saved : n ≤ r-e-K)
  | preparedSmall (oneLayer : r ≤ g) (ok : ready) (fit : r-y ≤ L+(h+K)+e)
  | funded (full : g < r) (available : 0 < B.P r n h g) (fit : B.P r n h g ≤ m)
  | preparedFull (full : g < r) (ok : ready) (excess : m < B.P r n h g)
      (capacity : r-y ≤ L+(h+K)+e ∨ m ≤ L+h)
  | early (limit : r ≤ R₀) (oneLayer : r ≤ g)
  | path (earlyPassed : R₀ < r) (crosses : n+h ≤ t*d+B.D (r-t))
      (fullEnd : g < r → m+B.D (r-g) < n+h)
  | repair (failed : t*d+B.D (r-t) < n+h)
      (payment : ∀ stock : Int, h+K < stock →
        ∃ p, p = t*d-h ∧ 0 ≤ p ∧ p ≤ L ∧ p+h = t*d ∧
             K+1+t*d ≤ stock+p ∧ K+t ≤ stock+p)
  | last (full : g < r) (tooFew : r-g ≤ t) (release : t*d < h)
      (paid : LastPayment r n h g m d)
  | replacement (release : t*d < h) (supply : K < r-t)
      (capacity : r-t ≤ (h+K)+(e+t)+(n-t*d))
      (unshifted : r ≤ h+K+e+n-t*(d-2))
  | promoted (many : t < r-g) (release : t*d < h)
      (exit : Promoted B (r-t) (n-t*d) h g (m-t) (e+t) K b (L-t*d) y)

/-- Numerical exhaustion of Sections 5A and 5B, with no bound on either
population or on the number of layers. -/
theorem Second.classify {ready : Prop} (S : B.Second r n s b L)
    (Y : Designated B r b y) (hh : 0 ≤ h) (hK : 1 ≤ K) (he : 0 ≤ e)
    (hm : 0 ≤ m) (hg : g = m+e+K) (data : ready ∨ PromotionData m g t d R₀) :
    Secondary B ready r n h g m e K t d R₀ b L y := by
  have hb := S.b_nonneg
  have hn := S.budget
  have hL := S.low
  have hy := Y.enough
  by_cases short : r-y ≤ L+(h+K)
  · exact Secondary.short short
  have rem : L+(h+K) < r-y := by omega
  have long := S.long Y rem
  by_cases price : r ≤ g ∧ n ≤ r-e-K
  · exact Secondary.price price.1 price.2
  by_cases funded : g < r ∧ B.P r n h g ≤ m
  · have hu := B.interval (x:=r-g) (y:=r-1) (by omega) (by omega)
    have hd := S.depth
    exact Secondary.funded funded.1 (by unfold P; omega) funded.2
  rcases data with ok | data
  · by_cases one : r ≤ g
    · exact Secondary.preparedSmall one ok (by omega)
    · have full : g < r := by omega
      have excess : m < B.P r n h g := by omega
      exact Secondary.preparedFull full ok excess
        (final_capacity hg full hn (by omega) Y.depth excess)
  have ht := data.positive
  have ht' := data.threshold
  have ht'' := data.population
  have hd := data.height
  have htm := data.lower
  by_cases early : r ≤ R₀
  · exact Secondary.early early (by omega)
  by_cases path : n+h ≤ t*d+B.D (r-t)
  · exact Secondary.path (by omega) path (by unfold P at funded; omega)
  have failed : t*d+B.D (r-t) < n+h := by omega
  by_cases repair : h ≤ t*d
  · exact Secondary.repair failed
      (fun _ spare => S.repair_payment Y (by omega) ht (by omega) hd rem failed repair spare)
  have release : t*d < h := by omega
  by_cases many : t < r-g
  · exact Secondary.promoted many release
      (S.promote Y hg (by omega) (by omega) ht hd many rem failed)
  by_cases pay : g < r ∧ n-(r-g)*d ≤ m-(r-g)
  · exact Secondary.last pay.1 (by omega) release
      (short_transfer (by omega) (by omega) htm (by omega) hh (by omega) failed pay.2)
  have gap : r < n+e+K := by
    by_cases one : r ≤ g
    · omega
    · exact (too_many_for_last hg (by omega) hd (by omega)).2
  have hcap := replacement_capacity (by omega) ht hd release long gap
  exact Secondary.replacement release hcap.1 hcap.2.1 hcap.2.2

end Bid


/-! ## Quantitative bounds for G targets observed from F -/

section Caps

variable {ι : Type} {B : Bid} {U : Int} {H : Int → Int}
variable {r u n s y b L q S rho w d R ell : Int}

/-- A witness attaining the bid at y cannot grow by a whole A during
the next z B copies. This gives the key product inequality without
dividing by the bidder's value. -/
theorem Envelope.delay (E : Envelope ι U H) {z : Int}
    (hy : 0 < y) (hz : 0 ≤ z) (hb : 0 ≤ b)
    (paid : b*U ≤ H y) (gap : H (y+z) < H y + U) : b*z < y := by
  obtain ⟨i, hi⟩ := E.attained y (by omega)
  have hn := E.nonneg i
  have hρ := E.slope i
  have hg := E.bound (y+z) (by omega) i
  rw [Int.add_mul] at hg
  have hs : z * E.rho i < U := by omega
  by_cases hz' : b = 0
  · rw [hz', Int.zero_mul]
    exact hy
  · have hmul := Int.mul_lt_mul_of_pos_left hs (show 0 < b by omega)
    rw [← Int.mul_assoc] at hmul
    exact Int.lt_of_mul_lt_mul_right (show (b*z)*E.rho i < y*E.rho i by omega)
      (by omega)

theorem Bid.Second.delay (E : Envelope ι B.unit B.H)
    (A : B.Second r n s b L) (Y : Bid.Designated B r b y) :
    b*(r-y-1) < y := by
  have hb := A.b_nonneg
  have hy := Y.enough
  have hw := Y.fits
  apply E.delay (by omega) (by omega) hb Y.payment
  rw [show y+(r-y-1) = r-1 by omega]
  have hu := A.right
  rw [Int.add_mul, Int.one_mul] at hu
  have hl := Y.payment
  omega

/-- The second crossing estimate on the count of layers available while
a not-yet-placed B is still in the pool, allowing promotions. -/
theorem layer_count_after_promotions {g t d h k : Int}
    (hg : 2 ≤ g) (ht : 1 ≤ t) (hh : t*d < h) (hk : h < k)
    (large : L+k < R) (hq : 0 ≤ q)
    (stock : q*g ≤ R-t-(L-t*d)-1) :
    L+q+2 ≤ R := by
  have hmul := Int.mul_le_mul_of_nonneg_left hg hq
  omega

theorem layer_count {g k : Int} (hg : 2 ≤ g) (hk : 1 ≤ k)
    (large : L+k < R) (hq : 0 ≤ q)
    (stock : q*g ≤ R-L-1) : L+q+2 ≤ R := by
  have hmul := Int.mul_le_mul_of_nonneg_left hg hq
  omega

theorem observer_bound {x : Int} (hρ : rho ≤ B.unit)
    (hu : x ≤ u) (hq : 0 ≤ q) (bid : x*rho-S ≤ B.H x) :
    (x-q)*B.unit - B.H x ≤ u*(B.unit-rho)+S-q*rho := by
  have hu' := Int.mul_le_mul_of_nonneg_right hu (show 0 ≤ B.unit-rho by omega)
  have hq' := Int.mul_le_mul_of_nonneg_left hρ hq
  rw [Int.mul_sub x] at hu'
  rw [Int.sub_mul]
  omega

/-- Equation (8) of the full-layer proof. The observer pays the
ordinary G deletion at the low F floor even during the last return. -/
theorem Bid.Second.observer_cap (E : Envelope ι B.unit B.H)
    (A : B.Second r n s b L) (Y : Bid.Designated B r b y)
    (hu : r ≤ u) (hρ : rho ≤ B.unit) (hq : 0 ≤ q)
    (bid : (r-1)*rho-S ≤ B.H (r-1)) (count : L+q+2 ≤ r-y)
    (hell : ell < n) :
    (ell+1)*B.unit ≤ u*(B.unit-rho)+S-q*rho := by
  have hr := A.r_pos
  have hb := A.b_nonneg
  have hL := A.low
  have hn := A.budget
  have delay := Bid.Second.delay E A Y
  have hm := Int.mul_le_mul_of_nonneg_left (show 2 ≤ r-y-1 by omega) hb
  have hcount : ell+1+(b+1) ≤ r-1-q := by omega
  have hm' := Int.mul_le_mul_of_nonneg_right hcount (show 0 ≤ B.unit by
    have := B.unit_pos
    omega)
  rw [Int.add_mul (ell+1)] at hm'
  have upper := A.right
  have lower := observer_bound hρ (show r-1 ≤ u by omega) hq bid
  omega

/-- Interpreting the bound for a lower role carrying M-u+ell A copies.
The largest F deletion from a position with q+1 bonus B removes a B. -/
theorem lower_deletion {M : Int}
    (cap : (ell+1)*U ≤ u*(U-rho)+S-q*rho) :
    (M-u+ell)*U + (u+q)*rho ≤ (M-1)*U+S := by
  rw [Int.add_mul, Int.one_mul, Int.mul_sub] at cap
  rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.one_mul]
  omega

/-- At the least bid replacing d A, a long remainder implies a large
initial B count. This is the estimate used for (6) in the full-layer
proof, including d = 0 in the undiscounted entry. -/
theorem Bid.many_delay (E : Envelope ι B.unit B.H)
    (hd : d = B.D w) (hy : d ≤ y) (hw : 2 ≤ w-y)
    (payment : d*B.unit-B.delta ≤ B.H y) :
    2*d-1 ≤ y := by
  by_cases h : 0 < d
  · have hu := B.floor_bounds w
    rw [← hd] at hu
    have hδ := B.small
    have pay : (d-1)*B.unit ≤ B.H y := by
      rw [Int.sub_mul, Int.one_mul]
      omega
    have delay := E.delay (show 0 < y by omega) (show 0 ≤ w-y by omega)
      (show 0 ≤ d-1 by omega) pay (by rw [show y+(w-y)=w by omega]; omega)
    have bound := Int.mul_le_mul_of_nonneg_left hw (show 0 ≤ d-1 by omega)
    omega
  · omega

theorem Bid.many_base_gap (E : Envelope ι B.unit B.H)
    (hd : d = B.D w) (hy : d ≤ y) (hw : 2 ≤ w-y)
    (payment : d*B.unit-B.delta ≤ B.H y) (hell : ell = 0 ∨ ell < d) :
    d+ell ≤ y := by
  have h := Bid.many_delay E hd hy hw payment
  omega

/-- Promoted version of the many-C estimate. In particular the shortfall
before promotion may be negative relative to the smaller menu. -/
theorem promoted_many_gap {g m t k P Q : Int}
    (hm : 1 ≤ m) (ht : 1 ≤ t) (hg : 3 ≤ g)
    (hP : 2 ≤ P) (hk : P < k)
    (hQ : 2 ≤ Q) (hstock : P+(Q-1)*g ≤ w-y)
    (hy : d ≤ y) (delay : 2*d-1 ≤ y)
    (hsave : (m+t)*ell < n) (hleft : n+k < w+g+t) :
    ell ≤ w-d-Q := by
  let X := w-d-Q
  have hmul := Int.mul_le_mul_of_nonneg_left
    (show 2 ≤ g by omega) (show 0 ≤ Q-2 by omega)
  rw [Int.sub_mul Q 2 g] at hmul
  rw [Int.sub_mul Q 1 g, Int.one_mul] at hstock
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hwide : w+P+g-5 ≤ 2*X := by dsimp [X]; omega
  have hmul' := Int.mul_le_mul_of_nonneg_left hX (show 0 ≤ m+t-2 by omega)
  rw [Int.mul_one, Int.sub_mul] at hmul'
  have bound : (m+t)*ell ≤ (m+t)*X := by omega
  exact Int.le_of_mul_le_mul_left bound (by omega)

/-- Common version of (6) for any number Q of additional G layers. -/
theorem Bid.many_cap {Q : Int} (hd : d = B.D w) (hQ : 1 ≤ Q)
    (hu : w ≤ u) (hρ : rho ≤ B.unit) (bid : w*rho-S ≤ B.H w)
    (gap : ell ≤ w-d-Q) :
    ell*B.unit+B.delta < u*(B.unit-rho)+S-(Q-1)*rho := by
  have lower := observer_bound hρ hu (show 0 ≤ Q-1 by omega) bid
  have upper := B.floor_bounds w
  rw [← hd] at upper
  have hgap := Int.mul_le_mul_of_nonneg_right
    (show ell+d+1 ≤ w-(Q-1) by omega) (show 0 ≤ B.unit by
      have := B.unit_pos
      omega)
  rw [Int.add_mul, Int.one_mul, Int.add_mul] at hgap
  omega

theorem many_deletion {M Q delta : Int}
    (cap : ell*U+delta < u*(U-rho)+S-(Q-1)*rho) :
    (M-u+ell)*U + (u+(Q-1))*rho ≤ M*U-delta+S := by
  rw [Int.mul_sub] at cap
  rw [Int.add_mul, Int.sub_mul, Int.add_mul]
  omega

end Caps


/-! ## Returning B copies from F in the last incomplete layer

Acyclicity here is stated directly in terms of the transitive closure of
strict envy. We first construct the set of donors with an arbitrary finite
cardinality. The subsequent proof uses the actual deletion inequalities
for all three goods on F.
-/

namespace Return

variable {ι : Type}

def Acyclic (edge : ι → ι → Prop) : Prop :=
  ∀ i, ¬Relation.TransGen edge i i

/-- There is a maximal element of the reachability order in every
nonempty finite list. The order need not be total. -/
theorem sink {edge : ι → ι → Prop} (acyclic : Acyclic edge)
    (xs : List ι) (nonempty : 0 < xs.length) :
    ∃ i, i ∈ xs ∧ ∀ j, j ∈ xs → ¬Relation.TransGen edge i j := by
  induction xs with
  | nil => simp at nonempty
  | cons x xs ih =>
    by_cases hx : 0 < xs.length
    · obtain ⟨i, hi, maximal⟩ := ih hx
      by_cases path : Relation.TransGen edge i x
      · refine ⟨x, by simp, ?_⟩
        intro j hj back
        rcases List.mem_cons.mp hj with h | h
        · subst j
          exact acyclic x back
        · exact maximal j h (path.trans back)
      · refine ⟨i, List.mem_cons.mpr (Or.inr hi), ?_⟩
        intro j hj back
        rcases List.mem_cons.mp hj with h | h
        · subst j
          exact path back
        · exact maximal j h back
    · have h0 := List.length_eq_zero_iff.mp (show xs.length=0 by omega)
      subst xs
      exact ⟨x, by simp, by simpa using acyclic x⟩

/-- Select exactly the requested number of donors. A selected agent has
no outgoing edge to an unselected eligible agent. -/
theorem select_sinks [DecidableEq ι] {edge : ι → ι → Prop} (acyclic : Acyclic edge)
    (eligible : List ι) (unique : eligible.Nodup) (need : Nat)
    (enough : need ≤ eligible.length) :
    ∃ chosen : List ι, chosen.Nodup ∧ chosen.length = need ∧ chosen ⊆ eligible ∧
      ∀ i, i ∈ chosen → ∀ j, j ∈ eligible → j ∉ chosen → ¬edge i j := by
  induction need generalizing eligible with
  | zero => exact ⟨[], by simp, rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, maximal⟩ := sink acyclic eligible (by omega)
    have hlen := List.length_erase_of_mem ha
    obtain ⟨ys, hy, len, sub, cut⟩ := ih (eligible.erase a) (unique.erase a) (by omega)
    refine ⟨a::ys, List.nodup_cons.mpr ⟨?_,hy⟩, by simp [len], ?_, ?_⟩
    · intro hin
      exact unique.not_mem_erase (sub hin)
    · intro i hi
      rcases List.mem_cons.mp hi with heq | hin
      · exact heq.symm ▸ ha
      · exact List.mem_of_mem_erase (sub hin)
    · intro i hi j hj outside henvy
      rcases List.mem_cons.mp hi with heq | hin
      · subst i
        exact maximal j hj (.single henvy)
      · have ne : j ≠ a := fun eq => outside (List.mem_cons.mpr (Or.inl eq))
        exact cut i hin j ((List.mem_erase_of_ne ne).mpr hj)
          (fun h => outside (List.mem_cons.mpr (Or.inr h))) henvy

/-- Counts are signed to make a single withdrawal a literal subtraction.
Validity is required and proved explicitly. -/
structure Slot where
  a : Int
  b : Int
  c : Int

def Slot.valid (X : Slot) : Prop := 0 ≤ X.a ∧ 0 ≤ X.b ∧ 0 ≤ X.c
def Slot.give (X : Slot) : Slot := ⟨X.a, X.b-1, X.c⟩

def value (U rho kappa : Int) (X : Slot) : Int :=
  X.a*U + X.b*rho + X.c*kappa

/-- The exact three single-good comparisons for a given observer. -/
def safe (U rho kappa own : Int) (X : Slot) : Prop :=
  (0 < X.a → value U rho kappa X - U ≤ own) ∧
  (0 < X.b → value U rho kappa X - rho ≤ own) ∧
  (0 < X.c → value U rho kappa X - kappa ≤ own)

theorem withdrawal (U rho kappa : Int) (X : Slot) :
    value U rho kappa X.give = value U rho kappa X - rho := by
  simp only [value, Slot.give, Int.sub_mul, Int.one_mul]
  omega

theorem safe_give {U rho kappa own : Int} {X : Slot}
    (old : safe U rho kappa own X) :
    safe U rho kappa (own-rho) X.give := by
  unfold safe at *
  rw [withdrawal]
  simp only [Slot.give]
  omega

theorem safe_give_right {U rho kappa own : Int} {X : Slot}
    (hρ : 0 ≤ rho) (old : safe U rho kappa own X) :
    safe U rho kappa own X.give := by
  have h := safe_give old
  unfold safe at *
  omega

/-- Local data at the terminal payment test. The primary bidder is D.
The history condition expresses the initial lower bounds preserved by
cycle improvements. The first alternative applies to original C owners,
including the tied receiver of a transferred C. -/
structure State (ι : Type) where
  U : Int
  M : Int
  q : Int
  b : Int
  y : Int
  D : ι
  rho : ι → Int
  kappa : ι → Int
  S : ι → Int
  X : ι → Slot
  valid : ∀ i, (X i).valid
  unit_pos : 0 < U
  q_nonneg : 0 ≤ q
  q_bound : q+1 ≤ M-1
  slopes : ∀ i, 0 < rho i ∧ rho i ≤ U
  surplus : ∀ i, 0 ≤ S i
  actual : ∀ i, (M-1)*U+S i ≤ value U (rho i) (kappa i) (X i)
  payment : ∀ i, kappa i+(q+1)*rho i ≤ value U (rho i) (kappa i) (X i)
  history : ∀ i, (M-1)*U+S i ≤ kappa i ∨
    (S i = 0 ∧ (i = D ∨ (M-1)*U+rho i ≤ value U (rho i) (kappa i) (X i)))
  designated : b*U ≤ y*rho D
  designated_del : ∀ i, (y-1)*rho i ≤ b*U+S i
  bare : ∀ i, 0 < (X i).c → (X i).a = 0 ∧ (X i).b = q+1 ∧ (X i).c = 1
  ordinary : ∀ i, (X i).c = 0 →
    (X i).a ≤ M ∧ (M-1 ≤ (X i).a ∨ ((X i).a = M-1-b ∧ y ≤ (X i).b))
  old : ∀ i j, safe U (rho i) (kappa i) (value U (rho i) (kappa i) (X i)) (X j)

namespace State

variable (T : State ι)

def v (i j : ι) := value T.U (T.rho i) (T.kappa i) (T.X j)
def floor (i : ι) := (T.M-1)*T.U + T.S i
def envy (i j : ι) : Prop := T.v i i < T.v i j
def canGive (i : ι) : Prop := T.floor i ≤ T.v i i - T.rho i

theorem reserve (i : ι) : T.kappa i + T.q*T.rho i ≤ T.v i i - T.rho i := by
  have hp := T.payment i
  rw [Int.add_mul, Int.one_mul] at hp
  unfold v
  omega

theorem exception {i : ι} (no : ¬T.canGive i) : i = T.D ∧ T.S i = 0 := by
  have h := T.reserve i
  have hq := Int.mul_le_mul_of_nonneg_right T.q_nonneg (show 0 ≤ T.rho i by
    have := T.slopes i
    omega)
  rw [Int.zero_mul] at hq
  unfold canGive floor at no
  unfold v at h no
  rcases T.history i with hc | ⟨hz, hd | hlow⟩
  · omega
  · exact ⟨hd,hz⟩
  · omega

theorem exception_slot {i : ι} (no : ¬T.canGive i)
    (positive : 0 < (T.X i).b) (ordinary : (T.X i).c = 0) :
    (T.X i).a = T.M-1-T.b ∧ (T.X i).b = T.y := by
  have hx := T.ordinary i ordinary
  have hs := T.slopes i
  obtain ⟨hi, hz⟩ := T.exception no
  have hp := T.designated
  rw [← hi] at hp
  unfold canGive floor v value at no
  rw [hz, ordinary, Int.zero_mul] at no
  rcases hx.2 with high | ⟨ha,hy⟩
  · have h₁ := Int.mul_le_mul_of_nonneg_right high (show 0 ≤ T.U by
      have := T.unit_pos
      omega)
    have h₂ := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (T.X i).b by omega)
      (show 0 ≤ T.rho i by omega)
    rw [Int.one_mul] at h₂
    omega
  · refine ⟨ha, ?_⟩
    by_cases eq : (T.X i).b = T.y
    · exact eq
    · have h₂ := Int.mul_le_mul_of_nonneg_right (show T.y+1 ≤ (T.X i).b by omega)
        (show 0 ≤ T.rho i by omega)
      rw [Int.add_mul, Int.one_mul] at h₂
      rw [ha, Int.sub_mul (T.M-1) T.b] at no
      omega

end State
end Return


namespace Return.State

variable {ι : Type} (T : State ι)

/-- Deleting C is checked separately. It can be cheaper than B to an
ordinary F observer. -/
theorem c_target {i j : ι} (hi : T.canGive i) (hc : 0 < (T.X j).c) :
    safe T.U (T.rho i) (T.kappa i) (T.v i i - T.rho i) (T.X j) := by
  obtain ⟨ha,hb,hc'⟩ := T.bare j hc
  have hr := T.reserve i
  have hq := T.q_nonneg
  have hs := T.surplus i
  have hv := T.slopes i
  have hslope := Int.mul_le_mul_of_nonneg_left hv.2 (show 0 ≤ T.q+1 by omega)
  have hlen := Int.mul_le_mul_of_nonneg_right T.q_bound
    (show 0 ≤ T.U by have := T.unit_pos; omega)
  unfold canGive floor at hi
  unfold safe value
  rw [ha,hb,hc',Int.zero_mul,Int.one_mul]
  rw [Int.add_mul,Int.one_mul] at hslope ⊢
  omega

theorem pure_target {i j : ι} (hi : T.canGive i) (hc : (T.X j).c = 0)
    (hb : (T.X j).b = 0) :
    safe T.U (T.rho i) (T.kappa i) (T.v i i - T.rho i) (T.X j) := by
  have hs := T.surplus i
  have hm := Int.mul_le_mul_of_nonneg_right (T.ordinary j hc).1
    (show 0 ≤ T.U by have := T.unit_pos; omega)
  unfold canGive floor at hi
  rw [Int.sub_mul,Int.one_mul] at hi
  unfold safe value
  rw [hc,hb,Int.zero_mul,Int.zero_mul]
  omega

theorem designated_target {i j : ι} (hi : T.canGive i) (hc : (T.X j).c = 0)
    (hb : 0 < (T.X j).b) (no : ¬T.canGive j) :
    safe T.U (T.rho i) (T.kappa i) (T.v i i - T.rho i) (T.X j) := by
  obtain ⟨ha,hb'⟩ := T.exception_slot no hb hc
  have hρ := T.slopes i
  have hd := T.designated_del i
  rw [Int.sub_mul, Int.one_mul] at hd
  unfold canGive floor at hi
  unfold safe value
  rw [ha,hb',hc,Int.zero_mul,Int.sub_mul (T.M-1) T.b]
  omega

/-- If a donor and an unchosen agent both qualify, full payment before
the withdrawal is exactly what the sink order provides. -/
theorem ordinary_target {i j : ι} (hc : (T.X j).c = 0) (paid : ¬ T.envy i j) :
    safe T.U (T.rho i) (T.kappa i) (T.v i i - T.rho i) (T.X j) := by
  have hρ := T.slopes i
  unfold envy v at paid
  unfold safe v
  omega

variable [DecidableEq ι]

def after (chosen : List ι) (i : ι) : Slot :=
  if i ∈ chosen then (T.X i).give else T.X i

/-- Validity, the two external floors, and EFX on all F targets. -/
def returned (chosen : List ι) : Prop :=
  (∀ i, (T.after chosen i).valid) ∧
  (∀ i, T.floor i ≤ value T.U (T.rho i) (T.kappa i) (T.after chosen i)) ∧
  (∀ i, T.kappa i + T.q*T.rho i ≤ value T.U (T.rho i) (T.kappa i) (T.after chosen i)) ∧
  (∀ i j, safe T.U (T.rho i) (T.kappa i)
    (value T.U (T.rho i) (T.kappa i) (T.after chosen i)) (T.after chosen j))

theorem cut_safe {chosen : List ι}
    (can : ∀ i, i ∈ chosen → 0 < (T.X i).b ∧ T.canGive i)
    (cut : ∀ i, i ∈ chosen → ∀ j, 0 < (T.X j).b → T.canGive j →
        j ∉ chosen → ¬ T.envy i j) :
    T.returned chosen := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have h := T.valid i
    unfold after
    split
    · rename_i sel
      have hb := (can i sel).1
      exact ⟨h.1, show 0 ≤ (T.X i).b-1 by omega, h.2.2⟩
    · exact h
  · intro i
    by_cases sel : i ∈ chosen
    · rw [after, if_pos sel, withdrawal]
      exact (can i sel).2
    · rw [after, if_neg sel]
      exact T.actual i
  · intro i
    by_cases sel : i ∈ chosen
    · rw [after, if_pos sel, withdrawal]
      exact T.reserve i
    · rw [after, if_neg sel]
      have h := T.reserve i
      have hρ := T.slopes i
      unfold v at h
      omega
  · intro i j
    have old := T.old i j
    by_cases his : i ∈ chosen
    · by_cases hjs : j ∈ chosen
      · rw [after, if_pos his, after, if_pos hjs, withdrawal]
        exact safe_give old
      rw [after, if_pos his, after, if_neg hjs, withdrawal]
      have hi := (can i his).2
      have valid := T.valid j
      by_cases hc : 0 < (T.X j).c
      · exact T.c_target hi hc
      have nc : (T.X j).c = 0 := by have := valid.2.2; omega
      by_cases hb : 0 < (T.X j).b
      · by_cases eligible : T.canGive j
        · exact T.ordinary_target nc (cut i his j hb eligible hjs)
        · exact T.designated_target hi nc hb eligible
      · exact T.pure_target hi nc (by have := valid.2.1; omega)
    · by_cases hjs : j ∈ chosen
      · rw [after, if_neg his, after, if_pos hjs]
        exact safe_give_right (by have := T.slopes i; omega) old
      · rw [after, if_neg his, after, if_neg hjs]
        exact old

/-- The list contains all current B owners. At most the original
designated bidder may need to be excluded. -/
theorem eligible_list {owners : List ι} (unique : owners.Nodup)
    (allB : ∀ i, i ∈ owners ↔ 0 < (T.X i).b) :
    ∃ eligible : List ι, eligible.Nodup ∧ owners.length ≤ eligible.length+1 ∧
      ∀ i, i ∈ eligible ↔ 0 < (T.X i).b ∧ T.canGive i := by
  by_cases hD : T.canGive T.D
  · refine ⟨owners, unique, by omega, ?_⟩
    intro i
    have hi : T.canGive i := by
      by_cases h : T.canGive i
      · exact h
      · have eq := (T.exception h).1
        exact eq.symm ▸ hD
    exact ⟨fun h => ⟨(allB i).mp h, hi⟩, fun h => (allB i).mpr h.1⟩
  · refine ⟨owners.erase T.D, unique.erase T.D, ?_, ?_⟩
    · by_cases h : T.D ∈ owners
      · rw [List.length_erase_of_mem h]
        omega
      · rw [List.erase_of_not_mem h]
        omega
    · intro i
      by_cases same : i = T.D
      · subst i
        simp [hD, unique.not_mem_erase]
      · have hi : T.canGive i := by
          by_cases h : T.canGive i
          · exact h
          · exact False.elim (same (T.exception h).1)
        rw [List.mem_erase_of_ne same, allB]
        simp [hi]

/-- The physical transfer. From any acyclic state satisfying the stated
price and history tests, arbitrarily many distinct B copies can be
returned up to one less than the number of B owners. -/
theorem terminal_return {owners : List ι} (unique : owners.Nodup)
    (allB : ∀ i, i ∈ owners ↔ 0 < (T.X i).b)
    (acyclic : Acyclic T.envy) (need : Nat) (enough : need < owners.length) :
    ∃ chosen : List ι, chosen.Nodup ∧ chosen.length = need ∧ chosen ⊆ owners ∧
      T.returned chosen := by
  obtain ⟨es, nodup, count, eligible⟩ := T.eligible_list unique allB
  obtain ⟨chosen, hnodup, size, sub, cut⟩ :=
    select_sinks acyclic es nodup need (by omega)
  have can : ∀ i, i ∈ chosen → 0 < (T.X i).b ∧ T.canGive i :=
    fun i h => (eligible i).mp (sub h)
  refine ⟨chosen, hnodup, size, ?_, T.cut_safe can ?_⟩
  · intro i h
    exact (allB i).mpr (can i h).1
  · intro i hi j hb give outside
    exact cut i hi j ((eligible j).mpr ⟨hb,give⟩) outside

end Return.State


namespace Return

variable {ι : Type} {γ : Type}

def Slot.addB (X : Slot) (d : Int) : Slot := ⟨X.a, X.b+d, X.c⟩

theorem add_value (U rho kappa d : Int) (X : Slot) :
    value U rho kappa (X.addB d) = value U rho kappa X + d*rho := by
  simp only [value, Slot.addB, Int.add_mul]
  omega

theorem safe_raise {U rho kappa own own' : Int} {X : Slot}
    (le : own ≤ own') (old : safe U rho kappa own X) :
    safe U rho kappa own' X := by
  unfold safe at *
  omega

/-- The G positions before the last B layer are described by a core
allocation with its common B additions stripped off. At the payment
test, some positions have already received the last B. -/
structure Outer (T : State ι) (γ : Type) where
  rho : γ → Int
  kappa : γ → Int
  core : γ → Slot
  u : Int
  ell : Int
  core_valid : ∀ i, (core i).valid
  slopes : ∀ i, T.U ≤ rho i
  base : ∀ j, ((core j).c = 0 ∧ 1 ≤ (core j).b ∧
      u ≤ (core j).b ∧ (core j).a+(core j).b ≤ T.M+ell) ∨
      ((core j).c = 1 ∧ (core j).a = 0 ∧ (core j).b = 0)
  core_floor : ∀ i, 0 ≤ value T.U (rho i) (kappa i) (core i) ∧
      kappa i ≤ value T.U (rho i) (kappa i) (core i)
  core_fair : ∀ i j, safe T.U (rho i) (kappa i)
    (value T.U (rho i) (kappa i) (core i)) (core j)
  cap : ∀ i, (ell+1)*T.U ≤ u*(T.U-T.rho i)+T.S i-T.q*T.rho i

namespace Outer

variable {T : State ι} (G : Outer T γ)

def finalG (j : γ) := (G.core j).addB (T.q+1)

theorem valid (j : γ) : (G.finalG j).valid := by
  have hc := G.core_valid j
  have hq := T.q_nonneg
  simp only [finalG,Slot.addB,Slot.valid]
  exact ⟨hc.1, by have := hc.2.1; omega, hc.2.2⟩

/-- All G positions finish with the same bonus count. For an old bare C
the additional B deletion requires the whole C comparison. -/
theorem mutual_G (i j : γ) : safe T.U (G.rho i) (G.kappa i)
    (value T.U (G.rho i) (G.kappa i) (G.finalG i)) (G.finalG j) := by
  have old := G.core_fair i j
  have hp := G.core_floor i
  have hρ := G.slopes i
  have hu := T.unit_pos
  unfold finalG safe
  rw [add_value,add_value]
  simp only [Slot.addB]
  unfold safe at old
  rcases G.base j with h | ⟨hc,ha,hb⟩
  · omega
  · have heq : value T.U (G.rho i) (G.kappa i) (G.core j) = G.kappa i := by
      simp [value, ha, hb, hc]
    omega

variable [DecidableEq ι]

/-- All F observers pay the final G targets, including observers who
just lost B. The bound on ordinary deletions is (8). -/
theorem from_F {chosen : List ι} (ret : T.returned chosen) (i : ι) (j : γ) :
    safe T.U (T.rho i) (T.kappa i)
      (value T.U (T.rho i) (T.kappa i) (T.after chosen i)) (G.finalG j) := by
  have floor := ret.2.1 i
  unfold State.floor at floor
  have reserve := ret.2.2.1 i
  have hρ := T.slopes i
  have hU := T.unit_pos
  have hs := T.surplus i
  unfold finalG safe
  rw [add_value]
  simp only [Slot.addB]
  rcases G.base j with ⟨hc,_,hu,hsum⟩ | ⟨hc,ha,hb⟩
  · have cap := lower_deletion (M:=T.M) (G.cap i)
    have hc' := Int.mul_le_mul_of_nonneg_right hsum (show 0 ≤ T.U by omega)
    have hu' := Int.mul_le_mul_of_nonneg_right hu (show 0 ≤ T.U-T.rho i by omega)
    rw [Int.add_mul, Int.add_mul] at hc'
    rw [Int.mul_sub, Int.mul_sub] at hu'
    rw [Int.add_mul,Int.sub_mul,Int.add_mul] at cap
    have heq : value T.U (T.rho i) (T.kappa i) (G.core j) =
        (G.core j).a*T.U+(G.core j).b*T.rho i := by simp [value,hc]
    rw [Int.add_mul (T.q) 1,Int.one_mul]
    omega
  · have hq := T.q_nonneg
    have hx := Int.mul_le_mul_of_nonneg_left hρ.2 (show 0 ≤ T.q+1 by omega)
    have hm := Int.mul_le_mul_of_nonneg_right T.q_bound (show 0 ≤ T.U by omega)
    have heq : value T.U (T.rho i) (T.kappa i) (G.core j) = T.kappa i := by
      simp [value, ha, hb, hc]
    rw [Int.add_mul T.q 1 (T.rho i),Int.one_mul] at hx ⊢
    omega

/-- The lower G owners awaiting their last B hold q bonus copies. The
others hold q+1. -/
def before [DecidableEq γ] (waiting : List γ) (i : γ) :=
  (G.core i).addB (if i ∈ waiting then T.q else T.q+1)

def sees_F [DecidableEq γ] (waiting : List γ) : Prop :=
  ∀ i j, safe T.U (G.rho i) (G.kappa i)
    (value T.U (G.rho i) (G.kappa i) (G.before waiting i)) (T.X j)

theorem to_F [DecidableEq γ] {waiting : List γ} (old : G.sees_F waiting)
    (chosen : List ι) (i : γ) (j : ι) :
    safe T.U (G.rho i) (G.kappa i)
      (value T.U (G.rho i) (G.kappa i) (G.finalG i)) (T.after chosen j) := by
  have hρ := G.slopes i
  have hu := T.unit_pos
  have grow : value T.U (G.rho i) (G.kappa i) (G.before waiting i) ≤
      value T.U (G.rho i) (G.kappa i) (G.finalG i) := by
    unfold before finalG
    rw [add_value, add_value]
    split
    · rw [Int.add_mul, Int.one_mul]
      omega
    · omega
  have h := safe_raise grow (old i j)
  unfold State.after
  split
  · exact safe_give_right (by omega) h
  · exact h

end Outer

/-- Inventory counting uses arbitrary duplicate-free lists, independently
of any representation of finite sets. -/
def total (f : ι → Int) (xs : List ι) : Int := (xs.map f).sum

theorem total_change [DecidableEq ι] (f g : ι → Int) (amount : Int)
    (xs selected : List ι) (uniq : xs.Nodup) (uniq' : selected.Nodup)
    (inside : selected ⊆ xs)
    (change : ∀ i, i ∈ xs → g i = f i + if i ∈ selected then amount else 0) :
    total g xs = total f xs + selected.length*amount := by
  induction xs generalizing selected with
  | nil =>
    have h : selected = [] := by
      cases selected with
      | nil => rfl
      | cons i is => exact False.elim (by have hh := inside (by simp : i ∈ i::is); simp at hh)
    simp [total,h]
  | cons x xs ih =>
    have hx := List.nodup_cons.mp uniq
    have hmem := change x (by simp)
    have sub : selected.erase x ⊆ xs := by
      intro i hi
      have h := List.mem_cons.mp (inside (List.mem_of_mem_erase hi))
      rcases h with eq | ok
      · subst i
        exact False.elim (uniq'.not_mem_erase hi)
      · exact ok
    have hchange : ∀ i, i ∈ xs →
        g i = f i + if i ∈ selected.erase x then amount else 0 := by
      intro i hi
      have ne : i ≠ x := fun e => hx.1 (e ▸ hi)
      simp only [List.mem_erase_of_ne ne]
      exact change i (List.mem_cons.mpr (Or.inr hi))
    have htail := ih (selected.erase x) hx.2 (uniq'.erase x) sub hchange
    simp only [total,List.map_cons,List.sum_cons] at htail ⊢
    by_cases hit : x ∈ selected
    · rw [if_pos hit] at hmem
      have hlen := List.length_erase_of_mem hit
      have hpos := List.length_pos_iff_exists_mem.mpr ⟨x,hit⟩
      have eq : ((selected.erase x).length:Int) = (selected.length:Int)-1 := by omega
      rw [eq,Int.sub_mul,Int.one_mul] at htail
      omega
    · rw [if_neg hit] at hmem
      rw [List.erase_of_not_mem hit] at htail
      omega

end Return


namespace Return.Outer

variable {ι γ : Type} {T : State ι} (G : Outer T γ) [DecidableEq ι] [DecidableEq γ]

def rowB : Sum ι γ → Int := Sum.elim T.rho G.rho
def rowC : Sum ι γ → Int := Sum.elim T.kappa G.kappa
def final (chosen : List ι) : Sum ι γ → Slot :=
  Sum.elim (T.after chosen) G.finalG
def old (waiting : List γ) : Sum ι γ → Slot :=
  Sum.elim T.X (G.before waiting)

/-- Literal EFX on the union of the two populations. -/
def Fair (X : Sum ι γ → Slot) : Prop :=
  ∀ i j, safe T.U (G.rowB i) (G.rowC i)
    (value T.U (G.rowB i) (G.rowC i) (X i)) (X j)

def stock (F : List ι) (A : List γ) (X : Sum ι γ → Slot) (p : Slot → Int) :=
  total (fun i => p (X (.inl i))) F + total (fun j => p (X (.inr j))) A

theorem fair_return {chosen : List ι} {waiting : List γ}
    (ret : T.returned chosen) (prior : G.sees_F waiting) :
    (∀ i, (G.final chosen i).valid) ∧ G.Fair (G.final chosen) := by
  constructor
  · intro i
    cases i with
    | inl i => exact ret.1 i
    | inr i => exact G.valid i
  · intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact ret.2.2.2 i j
      | inr j => exact G.from_F ret i j
    | inr i =>
      cases j with
      | inl j => exact G.to_F prior chosen i j
      | inr j => exact G.mutual_G i j

theorem stock_return {F : List ι} {A : List γ} {chosen : List ι} {waiting : List γ}
    (noF : F.Nodup) (noG : A.Nodup) (uniq : chosen.Nodup) (wait : waiting.Nodup)
    (inF : chosen ⊆ F) (inG : waiting ⊆ A) :
    stock F A (G.final chosen) Slot.a = stock F A (G.old waiting) Slot.a ∧
    stock F A (G.final chosen) Slot.b = stock F A (G.old waiting) Slot.b +
      waiting.length - chosen.length ∧
    stock F A (G.final chosen) Slot.c = stock F A (G.old waiting) Slot.c := by
  have ids : ∀ i, (T.after chosen i).a = (T.X i).a ∧
      (T.after chosen i).c = (T.X i).c := by
    intro i
    unfold State.after
    split <;> exact ⟨rfl,rfl⟩
  have ha : (fun i => (T.after chosen i).a) = (fun i => (T.X i).a) :=
    funext fun i => (ids i).1
  have hc : (fun i => (T.after chosen i).c) = (fun i => (T.X i).c) :=
    funext fun i => (ids i).2
  have left := total_change (fun i => (T.X i).b) (fun i => (T.after chosen i).b)
    (-1) F chosen noF uniq inF (by
      intro i _
      by_cases h : i ∈ chosen
      · simp [State.after,h,Slot.give,Int.sub_eq_add_neg]
      · simp [State.after,h])
  have right := total_change (fun i => (G.before waiting i).b) (fun i => (G.finalG i).b)
    1 A waiting noG wait inG (by
      intro i _
      by_cases h : i ∈ waiting
      · simp [before,finalG,Slot.addB,h,Int.add_assoc]
      · simp [before,finalG,Slot.addB,h])
  simp only [stock,final,old,Sum.elim_inl,Sum.elim_inr]
  rw [ha,hc,left,right]
  exact ⟨rfl,by omega,rfl⟩

/-- A complete terminal lemma under the geometric and history hypotheses
of State and Outer. There are m waiting ordinary G owners and fewer than
m B copies in the pool. The operation collects the deficit in F, gives
each waiting G owner a B, consumes exactly the pool, and is EFX across
both populations. The initial G-to-F comparisons and acyclicity are
required at the time of the return. -/
theorem complete_last_layer {F : List ι} {A : List γ}
    (allF : ∀ i, i ∈ F) (allG : ∀ j, j ∈ A) (noF : F.Nodup) (noG : A.Nodup)
    {owners : List ι} {waiting : List γ} (uniq : owners.Nodup) (wait : waiting.Nodup)
    (allB : ∀ i, i ∈ owners ↔ 0 < (T.X i).b)
    (prior : G.sees_F waiting) (acyclic : Acyclic T.envy)
    {L h : Nat} (low : waiting.length ≤ L+h) (count : L+1+h ≤ owners.length)
    (spare : Nat) (short : spare < waiting.length) :
    ∃ chosen : List ι, chosen.Nodup ∧ chosen ⊆ owners ∧
      chosen.length+spare = waiting.length ∧
      (∀ i, (G.final chosen i).valid) ∧ G.Fair (G.final chosen) ∧
      stock F A (G.final chosen) Slot.a = stock F A (G.old waiting) Slot.a ∧
      stock F A (G.final chosen) Slot.b = stock F A (G.old waiting) Slot.b + spare ∧
      stock F A (G.final chosen) Slot.c = stock F A (G.old waiting) Slot.c := by
  obtain ⟨chosen, selected, size, sub, safe⟩ :=
    T.terminal_return uniq allB acyclic (waiting.length-spare) (by omega)
  obtain ⟨valid,fair⟩ := G.fair_return safe prior
  obtain ⟨ca,cb,cc⟩ := G.stock_return noF noG selected wait
    (fun i _ => allF i) (fun i _ => allG i)
  exact ⟨chosen,selected,sub,by omega,valid,fair,ca,by omega,cc⟩

end Return.Outer


/-! ## Finite envelopes and the funded full layer -/

namespace Envelope
variable {ι : Type}

/-- Pointwise maximum, with a designated ordinary row as its base. This
gives an explicit affine envelope, without a choice of maximizers as data. -/
def bidAt (rho S : ι → Int) (ordinary : ι) (z : Int) : List ι → Int
  | [] => z*rho ordinary
  | i::is => max (z*rho i-S i) (bidAt rho S ordinary z is)

theorem bid_upper (rho S : ι → Int) (ordinary : ι) (z : Int)
    (xs : List ι) (i : ι) (hi : i ∈ xs) :
    z*rho i-S i ≤ bidAt rho S ordinary z xs := by
  induction xs with
  | nil => simp at hi
  | cons j js ih =>
    rw [bidAt]
    rcases List.mem_cons.mp hi with eq | hm
    · subst i
      omega
    · have := ih hm
      omega

theorem bid_attained (rho S : ι → Int) (ordinary : ι) (z : Int)
    (xs : List ι) (h0 : S ordinary = 0) :
    ∃ i, bidAt rho S ordinary z xs = z*rho i-S i := by
  induction xs with
  | nil => exact ⟨ordinary, by simp [bidAt,h0]⟩
  | cons j js ih =>
    obtain ⟨i, hi⟩ := ih
    rw [bidAt,hi]
    rcases Int.le_total (z*rho j-S j) (z*rho i-S i) with h | h
    · exact ⟨i, by omega⟩
    · exact ⟨j, by omega⟩

def ofRows (U : Int) (rho S : ι → Int) (xs : List ι)
    (ordinary : ι) (h0 : S ordinary = 0)
    (all : ∀ i, i ∈ xs) (slope : ∀ i, 0 < rho i ∧ rho i < U)
    (nonneg : ∀ i, 0 ≤ S i) :
    Envelope ι U (fun z => bidAt rho S ordinary z xs) where
  rho := rho
  surplus := S
  slope := slope
  nonneg := nonneg
  ordinary := ⟨ordinary,h0⟩
  bound := fun z _ i => bid_upper rho S ordinary z xs i (all i)
  attained := fun z _ => bid_attained rho S ordinary z xs h0

end Envelope

namespace Bid

variable {ι : Type} {B : Bid} {w n h d p m s u r₀ ell : Int}

/-- The old full lower target, compared to the designated ordinary
bundle at depth d with w copies of B, after cancelling the common M. -/
def Covers (B : Bid) (u ell d w rho : Int) : Prop :=
  ell*B.unit ≤ (w-d)*B.unit + (u-w)*(B.unit-rho)

theorem covers_iff (B : Bid) (M u ell d w rho : Int) :
    B.Covers u ell d w rho ↔
    (M-u+ell)*B.unit + u*rho ≤ (M-d)*B.unit + w*rho := by
  unfold Covers
  rw [Int.sub_mul, Int.sub_mul, Int.mul_sub u, Int.mul_sub w,
      Int.add_mul, Int.sub_mul, Int.sub_mul M d]
  omega

/-- The residual gap T in (1) of JUMP_G_PAID. -/
def gap (B : Bid) (r₀ : Int) := (r₀-1)*B.unit - B.H (r₀-1)

/-- If the winner at w misses the lower comparison, it misses the
rounded depth itself, and the residual number of copies is short. -/
theorem miss_lower (E : Envelope ι B.unit B.H) {i : ι}
    (hu : w ≤ u) (best : B.H w = w*E.rho i - E.surplus i)
    (cap : ell*B.unit ≤ u*(B.unit-E.rho i)+E.surplus i)
    (miss : ¬ B.Covers u ell d w (E.rho i)) :
    B.H w < d*B.unit ∧ w-d < ell := by
  have hs := E.slope i
  have hmul := Int.mul_le_mul_of_nonneg_left
    (show 0 ≤ B.unit-E.rho i by omega) (show 0 ≤ u-w by omega)
  rw [Int.mul_zero] at hmul
  unfold Covers at miss
  have bound : w-d < ell := Int.lt_of_mul_lt_mul_right
    (show (w-d)*B.unit < ell*B.unit by omega) (by have := B.unit_pos; omega)
  rw [Int.sub_mul, Int.sub_mul, Int.mul_sub w] at miss
  exact ⟨by omega,bound⟩

/-- Retargeting one step earlier, also used for the additional B in the
many-C construction. -/
theorem retarget (E : Envelope ι B.unit B.H) {i : ι}
    (hw : 1 ≤ w) (hr : w ≤ r₀) (hu : r₀ ≤ u)
    (price : (ell-1)*B.unit+B.delta < B.gap r₀)
    (paid : d*B.unit-B.delta ≤ (w-1)*E.rho i-E.surplus i) :
    B.Covers u ell d w (E.rho i) ∧
    d*B.unit-B.delta ≤ w*E.rho i-E.surplus i := by
  have bound := E.bound (r₀-1) (by omega) i
  have hρ := E.slope i
  have extend := Int.mul_le_mul_of_nonneg_right hu
    (show 0 ≤ B.unit-E.rho i by omega)
  unfold gap at price
  rw [Int.sub_mul,Int.one_mul,Int.sub_mul,Int.one_mul] at price
  rw [Int.sub_mul, Int.one_mul] at bound paid
  rw [Int.mul_sub,Int.mul_sub] at extend
  unfold Covers
  rw [Int.sub_mul,Int.sub_mul,Int.mul_sub,Int.mul_sub]
  omega

/-- The extra A transfer is paid for by precisely the margin supplied by
the failed lower comparison. This yields the strengthened G bound. -/
theorem repair_bound {rho S : Int} (hr : w ≤ r₀) (small : w-d < ell)
    (price : (ell-1)*B.unit+B.delta < B.gap r₀)
    (slope : B.unit ≤ rho)
    (offer : r₀*rho-S ≤ B.unit+B.H (r₀-1)) :
    w*rho-S < d*B.unit-B.delta := by
  have hgap := Int.mul_le_mul_of_nonneg_right (show w-d ≤ ell-1 by omega)
    (show 0 ≤ B.unit by have := B.unit_pos; omega)
  have hmul := Int.mul_le_mul_of_nonneg_left slope (show 0 ≤ r₀-w by omega)
  unfold gap at price
  rw [Int.sub_mul r₀,Int.one_mul] at price
  rw [Int.sub_mul w d] at hgap
  rw [Int.sub_mul,Int.sub_mul] at hmul
  omega

/-- Subdivision of the funded branch. The four constructors correspond
to the original concentrated bidder, the bidder one step earlier, the
extra transfer, and a distribution starting at an integer bid. -/
inductive FundedExit (E : Envelope ι B.unit B.H) (r₀ u ell w n s h m d p : Int) : Prop where
  | concentrated (i : ι) (bid : B.H w = w*E.rho i-E.surplus i)
      (del : B.H (w-1) ≤ d*B.unit) (reaches : d*B.unit-B.delta ≤ B.H w)
      (lower : p=m ∨ B.Covers u ell d w (E.rho i))
  | earlier (i : ι) (bid : B.H (w-1) = (w-1)*E.rho i-E.surplus i)
      (del : B.H (w-1) ≤ d*B.unit)
      (reaches : d*B.unit-B.delta ≤ w*E.rho i-E.surplus i)
      (lower : B.Covers u ell d w (E.rho i))
  | repair (fit : p+1 ≤ m) (paid : B.Spread w n s h (d-1) 0 (p+1))
      (g_bound : ∀ rho S, B.unit ≤ rho → r₀*rho-S ≤ B.unit+B.H (r₀-1) →
        w*rho-S < d*B.unit-B.delta)
  | distribute (paid : B.Spread w n s h d 0 p)

theorem funded_exit (E : Envelope ι B.unit B.H) (hw : 1 ≤ w) (hr : w ≤ r₀)
    (hu : r₀ ≤ u) (hs : 1 ≤ s)
    (hd : d = B.D w) (hp : p = n+h-d) (fit : p ≤ m)
    (cap : ∀ i, ell*B.unit ≤ u*(B.unit-E.rho i)+E.surplus i)
    (price : (ell-1)*B.unit+B.delta < B.gap r₀) :
    FundedExit E r₀ u ell w n s h m d p := by
  have hb := B.floor_bounds w
  rw [← hd] at hb
  have hδ := B.small
  have hpos := B.positive
  have hd₀ := B.depth_bounds (z:=w) (by omega)
  have hint := B.interval (x:=w-1) (y:=w) (by omega) (by omega)
  by_cases del : B.H (w-1) ≤ d*B.unit
  · obtain ⟨i,best⟩ := E.attained w (by omega)
    by_cases covered : p=m ∨ B.Covers u ell d w (E.rho i)
    · exact FundedExit.concentrated i best del (by omega) covered
    have bad := miss_lower (d:=d) E (show w ≤ u by omega) best (cap i)
      (fun h => covered (.inr h))
    by_cases early : d*B.unit-B.delta ≤ B.H (w-1)
    · obtain ⟨j,hj⟩ := E.attained (w-1) (by omega)
      have good := retarget (d:=d) E (i:=j) hw hr hu price (by omega)
      exact FundedExit.earlier j hj del good.2 good.1
    · have positive : 1 ≤ d := by
        have hn := B.interval (x:=0) (y:=w-1) (by omega) (by omega)
        rw [B.origin] at hn
        by_cases dz : d=0
        · rw [dz, Int.zero_mul] at early
          omega
        · omega
      refine FundedExit.repair (by omega) ?_ (fun _ _ => repair_bound hr bad.2 price)
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [Int.sub_mul,Int.one_mul]
        omega
      · rw [show d-1+1=d by omega]
        omega
  · apply FundedExit.distribute
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [Int.add_mul, Int.one_mul]
    omega

end Bid


/-! ## Connections to the ladder and the rounded-price test -/

namespace Bid

variable {ι : Type} {B : Bid} {r n s M c A b L : Int}

/-- An integer ceiling in the common unit. -/
def ceil (B : Bid) (x : Int) := -((-x)/B.unit)

theorem ordinary_cost (B : Bid) {M c : Int} (hc : c = M*B.unit-B.delta)
    (r : Int) :
    B.ceil (c-(B.unit+B.H (r-1))) = M-1-B.D (r-1) := by
  have hp := B.unit_pos
  have rew : -(c-(B.unit+B.H (r-1))) =
      (B.H (r-1)+B.delta)+(1-M)*B.unit := by
    rw [Int.sub_mul,Int.one_mul]
    omega
  unfold ceil D
  rw [rew,Int.add_mul_ediv_right _ _ (show B.unit ≠ 0 by omega)]
  omega

/-- The integer b used by F_LADDER, in the same units as the envelope. -/
def ladderIndex (B : Bid) (r : Int) := (r*B.H (r-1))/((r-1)*B.unit)

theorem ladder_upper (B : Bid) (hr : 2 ≤ r) :
    B.H (r-1) < (B.ladderIndex r+1)*B.unit := by
  have hpos := B.unit_pos
  have hp := Int.mul_pos (show 0 < r-1 by omega) hpos
  have hstep := B.strict_growth (x:=0) (y:=r-1) (by omega) (by omega)
  rw [B.origin] at hstep
  have bound := (Int.ediv_lt_iff_lt_mul hp).mp
    (show (r*B.H (r-1))/((r-1)*B.unit) < B.ladderIndex r+1 by
      change B.ladderIndex r < B.ladderIndex r+1
      omega)
  rw [← Int.mul_assoc,Int.mul_comm (B.ladderIndex r+1) (r-1),Int.mul_assoc] at bound
  have le : (r-1)*B.H (r-1) < (r-1)*((B.ladderIndex r+1)*B.unit) := by
    rw [Int.sub_mul,Int.one_mul]
    omega
  exact Int.lt_of_mul_lt_mul_left le (by omega)

/-- Translating either physical endpoint cost of F_LADDER (8) into the
deficit bound used by choose_layer. The parameter E is the ordinary G cost. -/
theorem from_ladder_cost {E : Int} (hr : 2 ≤ r)
    (hc : c = M*B.unit-B.delta) (hb : b = B.ladderIndex r)
    (cost : (s-1)*M + B.ceil (c-(B.unit+B.H (r-1))) + E < A ∨
      (s*(M-1)-b-1+E < A ∧ B.unit-B.delta < B.H (r-1)-b*B.unit)) :
    B.LadderEnd r (s*M+E-A) s b := by
  rcases cost with regular | ⟨late,hoff⟩
  · rw [B.ordinary_cost hc, Int.sub_mul, Int.one_mul] at regular
    exact Or.inl (by omega)
  · rw [Int.mul_sub, Int.mul_one] at late
    refine Or.inr ⟨by omega, ?_, ?_⟩
    · rw [Int.add_mul, Int.one_mul]
      omega
    · rw [hb]
      exact B.ladder_upper hr

/-- Convexity in the exact form required to recognize the ladder index
again after taking a further full shift. -/
theorem ratio_step (E : Envelope ι B.unit B.H) (hr : 1 ≤ r) :
    r*B.H (r-1) ≤ (r-1)*B.H r := by
  obtain ⟨i, hi⟩ := E.attained (r-1) (by omega)
  have hn := E.nonneg i
  have h := E.bound r (by omega) i
  have hi' : B.H (r-1) + E.rho i ≤ B.H r := by
    rw [Int.sub_mul, Int.one_mul] at hi
    omega
  have hm := Int.mul_le_mul_of_nonneg_left hi' (show 0 ≤ r-1 by omega)
  rw [Int.mul_add, Int.sub_mul (r) 1 (B.H (r-1)), Int.one_mul] at hm
  omega

theorem Second.shifted_index (E : Envelope ι B.unit B.H)
    (S : B.Second r n s b L) (endpt : B.H r < (b+1)*B.unit) :
    B.ladderIndex r = b := by
  have h₁ := S.left
  have hr := S.r_pos
  have hb := S.b_nonneg
  have hδ := B.small
  have hu := B.unit_pos
  have hbu := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ B.unit by omega)
  rw [Int.zero_mul] at hbu
  rw [Int.add_mul, Int.one_mul] at h₁
  have hr' : 0 < r-1 := by
    by_cases eq : r-1 = 0
    · rw [eq,B.origin] at h₁
      omega
    · omega
  have hp := Int.mul_pos hr' hu
  have hmul := Int.mul_le_mul_of_nonneg_left (show b*B.unit ≤ B.H (r-1) by omega)
    (show 0 ≤ r-1 by omega)
  have lower : b ≤ B.ladderIndex r := by
    apply (Int.le_ediv_iff_mul_le hp).mpr
    rw [← Int.mul_assoc, Int.mul_comm b (r-1), Int.mul_assoc]
    rw [Int.sub_mul r 1 (B.H (r-1)), Int.one_mul] at hmul
    omega
  have upper : B.ladderIndex r < b+1 := by
    apply (Int.ediv_lt_iff_lt_mul hp).mpr
    rw [← Int.mul_assoc, Int.mul_comm (b+1) (r-1), Int.mul_assoc]
    have hs := ratio_step E hr
    have hlt := Int.mul_lt_mul_of_pos_left endpt hr'
    omega
  omega

/-- A failed whole-target comparison on F supplies the integer bound
needed for both rounded-price tests, including the price of C. -/
theorem rounded_price {u rho S ell v : Int} (hr : r ≤ u)
    (hρ : rho ≤ B.unit)
    (failed : u*(B.unit-rho)+S < ell*B.unit)
    (price : (ell-1)*B.unit+B.delta < B.gap r)
    (round : r*rho-S ≤ v*B.unit) :
    r-ell+1 ≤ v ∧ B.unit+B.H (r-1) < v*B.unit-B.delta := by
  have hp := B.unit_pos
  have hm := Int.mul_le_mul_of_nonneg_right hr (show 0 ≤ B.unit-rho by omega)
  rw [Int.mul_sub r] at hm
  have hv := Int.lt_of_mul_lt_mul_right
    (show (r-ell)*B.unit < v*B.unit by rw [Int.sub_mul]; omega) (by omega)
  have bound := Int.mul_le_mul_of_nonneg_right
    (show r-ell+1 ≤ v by omega) (show 0 ≤ B.unit by omega)
  rw [Int.add_mul,Int.one_mul,Int.sub_mul] at bound
  unfold gap at price
  rw [Int.sub_mul,Int.one_mul,Int.sub_mul,Int.one_mul] at price
  omega

/-- A positive deficit above the original reserve implies that at least
one complete layer has already been set aside. -/
theorem positive_upper_shift {r₀ n₀ f g : Int} {j : Nat}
    (hn : n₀ ≤ 0) (hg : 1 ≤ g) (rise : 0 < n₀+j*f) :
    1 ≤ j ∧ r₀-j*g ≤ r₀-g ∧ r₀-j*g ≤ r₀-1 := by
  have hj : 1 ≤ j := by
    by_cases h : j=0
    · subst j
      simp at rise
      omega
    · omega
  have hmul := Int.mul_le_mul_of_nonneg_right
    (show (1:Int) ≤ j by omega) (show 0 ≤ g by omega)
  rw [Int.one_mul] at hmul
  omega

theorem reserve_fits {r₀ f g reserve : Int} {j : Nat}
    (ok : B.available r₀ (reserve-A) f g j)
    (hg : 0 ≤ g) (bound : r₀ ≤ reserve) :
    0 ≤ A-j*f := by
  have hr := ok.1
  have ha := ok.2
  have hD := B.depth_bounds (z:=r₀-j*g) (by omega)
  have hm := Int.mul_le_mul_of_nonneg_left hg (show 0 ≤ (j:Int) by omega)
  rw [Int.mul_zero] at hm
  omega

end Bid


/-! ## Improving away all strict envy cycles

This section removes the acyclicity hypothesis from the terminal result.
First a repeated vertex in a directed walk yields a simple cycle, which
permutes distinct physical positions. Then an integer maximum over weakly
improving permutations supplies an acyclic assignment at the same stock.
-/

namespace Return

variable {ι : Type}

/-- Interior vertices of a nonempty directed walk. -/
private def walk (edge : ι → ι → Prop) (x : ι) (ys : List ι) (z : ι) : Prop :=
  match ys with
  | [] => edge x z
  | y :: tail => edge x y ∧ walk edge y tail z

private theorem walk_extend {edge : ι → ι → Prop} {x y z : ι} {ys : List ι}
    (p : walk edge x ys y) (e : edge y z) : walk edge x (ys++[y]) z := by
  induction ys generalizing x with
  | nil => exact ⟨p,e⟩
  | cons a tail ih => exact ⟨p.1,ih p.2⟩

private theorem as_walk {edge : ι → ι → Prop} {x y : ι}
    (p : Relation.TransGen edge x y) : ∃ ys, walk edge x ys y := by
  induction p with
  | single e => exact ⟨[], e⟩
  | tail _ e ih =>
    obtain ⟨xs,p⟩ := ih
    exact ⟨_,walk_extend p e⟩

private theorem walk_prefix {edge : ι → ι → Prop} {x y z : ι} {ys : List ι}
    (p : walk edge x ys z) (mem : y ∈ ys) :
    ∃ ws, ws.Sublist ys ∧ y ∉ ws ∧ walk edge x ws y := by
  induction ys generalizing x with
  | nil => simp at mem
  | cons a tail ih =>
    by_cases h : y = a
    · subst a
      exact ⟨[],by simp,by simp,p.1⟩
    · obtain ⟨ws,sub,none,walks⟩ := ih p.2 ((List.mem_cons.mp mem).resolve_left h)
      exact ⟨a::ws,sub.cons₂ a,by simp [h,none],p.1,walks⟩

private theorem simple_or_cycle {edge : ι → ι → Prop} {x z : ι} {ys : List ι}
    (p : walk edge x ys z) :
    (x::ys).Nodup ∨ ∃ a as, (a::as).Nodup ∧ walk edge a as a := by
  induction ys generalizing x with
  | nil => exact Or.inl (by simp)
  | cons y tail ih =>
    rcases ih p.2 with simple | cycle
    · by_cases hx : x ∈ y::tail
      · obtain ⟨ws,sub,none,walks⟩ := walk_prefix p hx
        exact Or.inr ⟨x,ws,List.nodup_cons.mpr ⟨none,simple.sublist sub⟩,walks⟩
      · exact Or.inl (List.nodup_cons.mpr ⟨hx,simple⟩)
    · exact Or.inr cycle

section Reordering
variable [DecidableEq ι]

private def forward (last : ι) : List ι → ι → ι
  | [], i => i
  | [x], i => if i=x then last else i
  | x::y::xs, i => if i=x then y else forward last (y::xs) i

private theorem forward_outside {last i : ι} {xs : List ι} (outside : i ∉ xs) :
    forward last xs i = i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne : i ≠ x := fun eq => outside (List.mem_cons.mpr (Or.inl eq))
    have h : i ∉ xs := fun mem => outside (List.mem_cons.mpr (Or.inr mem))
    cases xs with
    | nil => simp [forward,ne]
    | cons y tail => simpa only [forward,ne,if_false] using ih h

private theorem forward_inside {edge : ι → ι → Prop} {x y i : ι} {xs : List ι}
    (w : walk edge x xs y) (mem : i ∈ x::xs) : edge i (forward y (x::xs) i) := by
  induction xs generalizing x with
  | nil =>
    have hi := List.mem_singleton.mp mem
    subst i
    simpa [forward] using (show edge x y from w)
  | cons a tail ih =>
    by_cases hi : i = x
    · subst i
      simpa [forward] using (show edge x a from w.1)
    · rw [forward,if_neg hi]
      exact ih w.2 ((List.mem_cons.mp mem).resolve_left hi)

private theorem forward_image {last x : ι} {xs : List ι} (nd : (x::xs).Nodup) :
    (x::xs).map (forward last (x::xs)) = xs++[last] := by
  induction xs generalizing x with
  | nil => simp [forward]
  | cons y tail ih =>
    have fresh := (List.nodup_cons.mp nd).1
    have eq : (y::tail).map (forward last (x::y::tail)) =
        (y::tail).map (forward last (y::tail)) := by
      apply List.map_congr_left
      intro i hi
      have ne : i ≠ x := fun e => fresh (e ▸ hi)
      rw [forward,if_neg ne]
    rw [List.map_cons,eq,ih (List.nodup_cons.mp nd).2]
    simp [forward]

private theorem separate {xs whole : List ι} (nd : xs.Nodup) (sub : xs ⊆ whole) :
    ∃ rest, whole.Perm (xs++rest) := by
  induction xs generalizing whole with
  | nil => exact ⟨whole,.refl _⟩
  | cons a tail ih =>
    have ha : a ∈ whole := sub (by simp)
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    have inside : tail ⊆ whole.erase a := by
      intro i hi
      have ne : i ≠ a := fun e => fresh (e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons.mpr (Or.inr hi)))
    obtain ⟨rest,perm⟩ := ih nt inside
    exact ⟨rest,(List.perm_cons_erase ha).trans (perm.cons a)⟩

theorem rotate_cycle {edge : ι → ι → Prop} (xs : List ι)
    (complete : ∀ i, i ∈ xs) (nd : xs.Nodup) {i : ι}
    (cycle : Relation.TransGen edge i i) :
    ∃ p : ι → ι, (xs.map p).Perm xs ∧
      (∀ a, p a = a ∨ edge a (p a)) ∧ ∃ a, edge a (p a) := by
  obtain ⟨ys,w⟩ := as_walk cycle
  have loop : ∃ a as, (a::as).Nodup ∧ walk edge a as a := by
    rcases simple_or_cycle w with simple | found
    · exact ⟨i,ys,simple,w⟩
    · exact found
  obtain ⟨a,as,diff,path⟩ := loop
  let p := forward a (a::as)
  obtain ⟨rest,perm⟩ := separate diff (whole:=xs) (fun b _ => complete b)
  have disjoint := (List.nodup_append.mp (perm.nodup nd)).2.2
  have outside : rest.map p = rest := by
    have heq : rest.map p = rest.map id := by
      apply List.map_congr_left
      intro b hb
      exact forward_outside (fun h => disjoint b h b hb rfl)
    simpa using heq
  have on : (a::as).map p = as++[a] := forward_image diff
  refine ⟨p,?_,?_,a,forward_inside path (by simp)⟩
  · apply (perm.map p).trans
    rw [List.map_append,on,outside]
    have rotation : (as++[a]).Perm (a::as) := List.perm_append_comm
    exact (rotation.append_right rest).trans perm.symm
  · intro b
    by_cases hb : b ∈ a::as
    · exact Or.inr (forward_inside path hb)
    · exact Or.inl (forward_outside hb)

end Reordering
end Return


namespace Return

variable {ι : Type}

private def maxFromZero (f : ι → Int) : List ι → Int
  | [] => 0
  | i::xs => max (f i) (maxFromZero f xs)

private theorem maxFromZero_bound (f : ι → Int) {i : ι} {xs : List ι} (hi : i ∈ xs) :
    f i ≤ maxFromZero f xs := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    rw [maxFromZero]
    rcases List.mem_cons.mp hi with h | h
    · subst i
      omega
    · have := ih h
      omega

theorem total_mono {f g : ι → Int} (xs : List ι) (weak : ∀ a, f a ≤ g a) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    have := weak x
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem total_strict {f g : ι → Int} {xs : List ι} (weak : ∀ a, f a ≤ g a)
    {a : ι} (ha : a ∈ xs) (strict : f a < g a) :
    total f xs < total g xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have hx := weak x
    have htail := total_mono xs weak
    rcases List.mem_cons.mp ha with h | h
    · subst a
      simp only [total,List.map_cons,List.sum_cons] at htail ⊢
      omega
    · have := ih h
      simp only [total,List.map_cons,List.sum_cons] at this ⊢
      omega

theorem total_perm (f : ι → Int) {xs : List ι} {p : ι → ι} (perm : (xs.map p).Perm xs) :
    total (fun i => f (p i)) xs = total f xs := by
  have eq : ∀ l r : List Int, l.Perm r → l.sum = r.sum := by
    intro l r h
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ hl hr => exact hl.trans hr
  have h := eq _ _ (perm.map f)
  rw [List.map_map] at h
  exact h

private theorem attain_integer_maximum {α : Type} (P : α → Prop) (v : α → Int)
    (a : α) (ha : P a) (upper : Int) (cap : ∀ b, P b → v b ≤ upper) :
    ∃ b, P b ∧ ∀ c, P c → v c ≤ v b := by
  let good (k : Nat) := ∃ b, P b ∧ v b = v a + k
  have base : good 0 := ⟨a,ha,by simp⟩
  obtain ⟨k,_,⟨b,hb,hval⟩,last⟩ := last_bounded good base (upper - v a).toNat
  refine ⟨b,hb,?_⟩
  intro c hc
  have hcap := cap c hc
  by_cases low : v c ≤ v a
  · omega
  · have goodc : good (v c - v a).toNat := ⟨c,hc,by omega⟩
    have := last _ (by omega) goodc
    omega

/-- A finite set of rows always admits an acyclic assignment of the
same slots, weakly improving every row's own value. This is independent
of slot geometry. -/
theorem acyclic_assignment [DecidableEq ι] (xs : List ι)
    (complete : ∀ i, i ∈ xs) (nd : xs.Nodup) (v : ι → ι → Int) :
    ∃ p : ι → ι, (xs.map p).Perm xs ∧ (∀ i, v i i ≤ v i (p i)) ∧
      Acyclic (fun i j => v i (p i) < v i (p j)) := by
  let good (p : ι → ι) := (xs.map p).Perm xs ∧ ∀ i, v i i ≤ v i (p i)
  let score (p : ι → ι) := total (fun i => v i (p i)) xs
  let upper := total (fun i => maxFromZero (v i) xs) xs
  have idgood : good id := by
    exact ⟨by simp, fun _ => Int.le_refl _⟩
  have cap : ∀ p, good p → score p ≤ upper := by
    intro p _
    exact total_mono xs (fun i => maxFromZero_bound (v i) (complete (p i)))
  obtain ⟨p,⟨perm,weak⟩,winner⟩ := attain_integer_maximum good score id idgood upper cap
  refine ⟨p,perm,weak,?_⟩
  intro i cycle
  obtain ⟨q,qp,improvements,a,strict⟩ := rotate_cycle xs complete nd cycle
  have qweak : ∀ j, v j (p j) ≤ v j (p (q j)) := by
    intro j
    rcases improvements j with same | better
    · rw [same]
      omega
    · exact Int.le_of_lt better
  have better : good (p ∘ q) := by
    constructor
    · rw [← List.map_map]
      exact (qp.map p).trans perm
    · intro j
      exact Int.le_trans (weak j) (qweak j)
  have gain : score p < score (p ∘ q) :=
    total_strict qweak (complete a) strict
  have maxp := winner _ better
  omega

end Return


namespace Return

variable {ι γ : Type}

/-- Keep the physical slots and improve all F observers weakly. The
identity of the original bidder D is retained for the eligibility test. -/
def State.reorder (T : State ι) (p : ι → ι)
    (improve : ∀ i, T.v i i ≤ T.v i (p i)) : State ι where
  U := T.U
  M := T.M
  q := T.q
  b := T.b
  y := T.y
  D := T.D
  rho := T.rho
  kappa := T.kappa
  S := T.S
  X := fun i => T.X (p i)
  valid i := T.valid (p i)
  unit_pos := T.unit_pos
  q_nonneg := T.q_nonneg
  q_bound := T.q_bound
  slopes := T.slopes
  surplus := T.surplus
  actual i := Int.le_trans (T.actual i) (improve i)
  payment i := Int.le_trans (T.payment i) (improve i)
  history i := by
    rcases T.history i with hc | ⟨hz, hd | hw⟩
    · exact Or.inl hc
    · exact Or.inr ⟨hz,Or.inl hd⟩
    · exact Or.inr ⟨hz,Or.inr (Int.le_trans hw (improve i))⟩
  designated := T.designated
  designated_del := T.designated_del
  bare i := T.bare (p i)
  ordinary i := T.ordinary (p i)
  old i j := safe_raise (improve i) (T.old i (p j))

namespace Outer

variable {T : State ι} (G : Outer T γ)

def reorder (p : ι → ι) (improve : ∀ i, T.v i i ≤ T.v i (p i)) :
    Outer (T.reorder p improve) γ where
  rho := G.rho
  kappa := G.kappa
  core := G.core
  u := G.u
  ell := G.ell
  core_valid := G.core_valid
  slopes := G.slopes
  base := G.base
  core_floor := G.core_floor
  core_fair := G.core_fair
  cap := G.cap

variable [DecidableEq γ]

theorem reordered_stock {F : List ι} (A : List γ) {p : ι → ι}
    (perm : (F.map p).Perm F) (improve : ∀ i, T.v i i ≤ T.v i (p i))
    (waiting : List γ) (type : Slot → Int) :
    stock F A ((G.reorder p improve).old waiting) type =
      stock F A (G.old waiting) type := by
  exact congrArg (fun a => a + total (fun j => type (G.before waiting j)) A)
    (total_perm (fun i => type (T.X i)) perm)

/-- Terminal completion without a graph hypothesis. Order the same F
bundles by an improving permutation, then take the required number of
eligible donors. The assumptions refer only to the state before the
permutation and the raw size bounds. -/
theorem finish [DecidableEq ι] {F : List ι} {A : List γ}
    (allF : ∀ i, i ∈ F) (allG : ∀ j, j ∈ A) (noF : F.Nodup) (noG : A.Nodup)
    {waiting : List γ} (wait : waiting.Nodup) (prior : G.sees_F waiting)
    {L h : Nat} (low : waiting.length ≤ L+h)
    (count : L+1+h ≤ F.countP (fun i => decide (0 < (T.X i).b)))
    (spare : Nat) (short : spare < waiting.length) :
    ∃ X : Sum ι γ → Slot,
      (∀ i, (X i).valid) ∧ G.Fair X ∧
      stock F A X Slot.a = stock F A (G.old waiting) Slot.a ∧
      stock F A X Slot.b = stock F A (G.old waiting) Slot.b + spare ∧
      stock F A X Slot.c = stock F A (G.old waiting) Slot.c := by
  obtain ⟨p,perm,weak,acyclic⟩ := acyclic_assignment F allF noF T.v
  let U := T.reorder p weak
  let H := G.reorder p weak
  let pred (i : ι) := decide (0 < (T.X i).b)
  let owners := F.filter (pred ∘ p)
  have owner_list : ∀ i, i ∈ owners ↔ 0 < (U.X i).b := by
    intro i
    change i ∈ F.filter (pred ∘ p) ↔ 0 < (T.X (p i)).b
    simp [allF i,pred]
  have length : L+1+h ≤ owners.length := by
    have hp := perm.countP_eq pred
    rw [List.countP_map,List.countP_eq_length_filter] at hp
    exact hp.symm ▸ count
  have dups : owners.Nodup := noF.sublist List.filter_sublist
  have earlier : H.sees_F waiting := fun i j => prior i (p j)
  have graph : Acyclic U.envy := acyclic
  obtain ⟨chosen,_,_,_,valid,fair,ca,cb,cc⟩ :=
    H.complete_last_layer allF allG noF noG dups wait owner_list earlier graph
      low length spare short
  refine ⟨H.final chosen,valid,fair,?_,?_,?_⟩
  · exact ca.trans (G.reordered_stock A perm weak waiting Slot.a)
  · exact cb.trans (congrArg (fun z => z + (spare:Int))
      (G.reordered_stock A perm weak waiting Slot.b))
  · exact cc.trans (G.reordered_stock A perm weak waiting Slot.c)

end Outer
end Return


/-! ## The part of the incomplete layer before the return

After the C gifts, their holders all have the same physical C bundle.
Until every F row pays it, an acyclic improving permutation supplies an
ordinary source. This consumes B and keeps explicit bounds on every target.
-/

namespace Return

variable {ι : Type}

theorem reverse_acyclic {edge : ι → ι → Prop} (h : Acyclic edge) :
    Acyclic (fun i j => edge j i) := by
  have rev : ∀ {i j}, Relation.TransGen (fun a b => edge b a) i j →
      Relation.TransGen edge j i := by
    intro i j p
    induction p with
    | single h => exact .single h
    | tail _ h ih => exact (Relation.TransGen.single h).trans ih
  exact fun i p => h i (rev p)

theorem source {edge : ι → ι → Prop} (h : Acyclic edge)
    {xs : List ι} (cover : ∀ i, i ∈ xs) (nonempty : 0 < xs.length) :
    ∃ j, ∀ i, ¬edge i j := by
  obtain ⟨j,_,sink'⟩ := sink (reverse_acyclic h) xs nonempty
  exact ⟨j,fun i e => sink' i (cover i) (.single e)⟩

def inside (U : Int) (rho kappa : ι → Int) (X : ι → Slot) : Prop :=
  ∀ i j, safe U (rho i) (kappa i) (value U (rho i) (kappa i) (X i)) (X j)

def payC (rho kappa : ι → Int) (U Q : Int) (X : ι → Slot) : Prop :=
  ∀ i, kappa i + Q*rho i ≤ value U (rho i) (kappa i) (X i)

def sameC (Q : Int) (X : ι → Slot) : Prop :=
  ∀ i, 0 < (X i).c → (X i).a = 0 ∧ (X i).b = Q ∧ (X i).c = 1

def measure (xs : List ι) (X : ι → Slot) (type : Slot → Int) :=
  total (fun i => type (X i)) xs

def withB (xs : List ι) (X : ι → Slot) :=
  xs.countP (fun i => decide (0 < (X i).b))

/-- Every target after an arbitrary number of improving permutations
comes from an original slot. Only an ordinary slot can acquire extra B. -/
structure Progress (xs : List ι) (U : Int) (rho kappa : ι → Int)
    (X Y : ι → Slot) (spent : Int) : Prop where
  nonneg : 0 ≤ spent
  improve : ∀ i, value U (rho i) (kappa i) (X i) ≤ value U (rho i) (kappa i) (Y i)
  valid : ∀ i, (Y i).valid
  fair : inside U rho kappa Y
  targets : ∀ i, ∃ j d, 0 ≤ d ∧ d ≤ spent ∧ (0 < (X j).c → d = 0) ∧
      Y i = (X j).addB d
  massA : measure xs Y Slot.a = measure xs X Slot.a
  massB : measure xs Y Slot.b = measure xs X Slot.b + spent
  massC : measure xs Y Slot.c = measure xs X Slot.c
  owners : withB xs X ≤ withB xs Y

namespace Progress

variable {xs : List ι} {U Q : Int} {rho kappa : ι → Int} {X Y Z : ι → Slot}
variable {cost cost' : Int}

theorem fixedC (p : Progress xs U rho kappa X Y cost) (hx : sameC Q X) :
    sameC Q Y := by
  intro i hi
  obtain ⟨j,d,_,_,hc,hij⟩ := p.targets i
  rw [hij] at hi ⊢
  have hX : 0 < (X j).c := hi
  rw [hc hX]
  simpa [Slot.addB] using hx j hX

theorem compose (p : Progress xs U rho kappa X Y cost)
    (q : Progress xs U rho kappa Y Z cost') :
    Progress xs U rho kappa X Z (cost+cost') := by
  refine ⟨Int.add_nonneg p.nonneg q.nonneg, fun i => Int.le_trans (p.improve i)
    (q.improve i), q.valid, q.fair, ?_, q.massA.trans p.massA, ?_,
    q.massC.trans p.massC, Nat.le_trans p.owners q.owners⟩
  · intro i
    obtain ⟨j,e,he,hcost',ce,hij⟩ := q.targets i
    obtain ⟨k,d,hd,hcost,cd,hjk⟩ := p.targets j
    refine ⟨k,d+e,by omega,by omega,?_,?_⟩
    · intro hc
      have hcy : 0 < (Y j).c := by rw [hjk]; exact hc
      rw [cd hc,ce hcy]
      rfl
    · rw [hij,hjk]
      simp [Slot.addB,Int.add_assoc]
  · rw [q.massB,p.massB,Int.add_assoc]

theorem permute {p : ι → ι} (perm : (xs.map p).Perm xs)
    (hx : ∀ i, (X i).valid) (fair : inside U rho kappa X)
    (improve : ∀ i, value U (rho i) (kappa i) (X i) ≤
      value U (rho i) (kappa i) (X (p i))) :
    Progress xs U rho kappa X (fun i => X (p i)) 0 := by
  refine ⟨by omega,improve,fun i => hx (p i),?_,?_,
    total_perm (fun i => (X i).a) perm,?_,total_perm (fun i => (X i).c) perm,?_⟩
  · exact fun i j => safe_raise (improve i) (fair i (p j))
  · intro i
    exact ⟨p i,0,by omega,by omega,by simp,by simp [Slot.addB]⟩
  · rw [Int.add_zero]
    exact total_perm (fun i => (X i).b) perm
  · have eq := perm.countP_eq (fun i => decide (0 < (X i).b))
    rw [List.countP_map] at eq
    exact Nat.le_of_eq eq.symm

theorem start (xs : List ι) (hx : ∀ i, (X i).valid) (fair : inside U rho kappa X) :
    Progress xs U rho kappa X X 0 :=
  permute (p:=id) (by simp) hx fair (fun _ => Int.le_refl _)

private theorem count_mono {xs : List ι}
    (point : ∀ i, (X i).b ≤ (Y i).b) : withB xs X ≤ withB xs Y := by
  unfold withB
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h := point i
    rw [List.countP_cons,List.countP_cons]
    simp only [decide_eq_true_iff]
    split <;> split <;> omega

variable [DecidableEq ι]

def append (X : ι → Slot) (j i : ι) :=
  if i = j then (X i).addB 1 else X i

theorem ordinary_append (uniq : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (hx : ∀ i, (X i).valid) (fair : inside U rho kappa X)
    (slopes : ∀ i, 0 ≤ rho i ∧ rho i ≤ U) {j : ι}
    (ordinary : (X j).c = 0)
    (pays : ∀ i, value U (rho i) (kappa i) (X j) ≤
      value U (rho i) (kappa i) (X i)) :
    Progress xs U rho kappa X (append X j) 1 := by
  have hi : ∀ i, value U (rho i) (kappa i) (X i) ≤
      value U (rho i) (kappa i) (append X j i) := by
    intro i
    unfold append
    split
    · rw [add_value,Int.one_mul]
      have := slopes i
      omega
    · omega
  refine ⟨by omega,hi,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have v := hx i
    unfold append
    split
    · exact ⟨v.1,show 0 ≤ (X i).b+1 by have := v.2.1; omega,v.2.2⟩
    · exact v
  · intro i l
    apply safe_raise (hi i)
    by_cases eq : l = j
    · subst l
      rw [append,if_pos rfl]
      unfold safe
      rw [add_value,Int.one_mul]
      have hp := pays i
      have hs := slopes i
      have hz : ((X j).addB 1).c = 0 := ordinary
      omega
    · rw [append,if_neg eq]
      exact fair i l
  · intro i
    by_cases eq : i = j
    · subst i
      exact ⟨j,1,by omega,by omega,by omega,by simp [append]⟩
    · exact ⟨i,0,by omega,by omega,by simp,by simp [append,eq,Slot.addB]⟩
  · have eq : (fun i => (append X j i).a) = (fun i => (X i).a) := by
      funext i
      unfold append
      split <;> rfl
    unfold measure
    rw [eq]
  · have ht := total_change (fun i => (X i).b) (fun i => (append X j i).b)
      1 xs [j] uniq (by simp) (by intro i _; exact cover i)
      (by intro i _; by_cases h : i = j <;> simp [append,h,Slot.addB])
    simpa [measure] using ht
  · have eq : (fun i => (append X j i).c) = (fun i => (X i).c) := by
      funext i
      unfold append
      split <;> rfl
    unfold measure
    rw [eq]
  · apply count_mono
    intro i
    unfold append
    split
    · exact show (X i).b ≤ (X i).b+1 by omega
    · omega

end Progress
end Return


namespace Return
variable {ι : Type} {xs : List ι} {U Q : Int} {rho kappa : ι → Int}

/-- At every nonfinal step either the entire C bundle is paid for, or
some ordinary target can take another B after an improving permutation.
The output records how many B copies remain for the group repair. -/
theorem circulate [DecidableEq ι] (uniq : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (nonempty : 0 < xs.length) (slopes : ∀ i, 0 ≤ rho i ∧ rho i ≤ U)
    (fuel : Nat) (X : ι → Slot) (hx : ∀ i, (X i).valid)
    (fair : inside U rho kappa X) (hc : sameC Q X) :
    ∃ (Y : ι → Slot) (left : Nat), left ≤ fuel ∧
      Progress xs U rho kappa X Y ((fuel:Int)-left) ∧
      (left=0 ∨ payC rho kappa U Q Y) := by
  induction fuel generalizing X with
  | zero =>
    exact ⟨X,0,by omega,by simpa using Progress.start xs hx fair,Or.inl rfl⟩
  | succ fuel ih =>
    let v := fun i j => value U (rho i) (kappa i) (X j)
    obtain ⟨p,perm,weak,graph⟩ := acyclic_assignment xs cover uniq v
    let Y := fun i => X (p i)
    have steps : Progress xs U rho kappa X Y 0 := Progress.permute perm hx fair weak
    by_cases paid : payC rho kappa U Q Y
    · exact ⟨Y,fuel+1,by omega,by simpa using steps,Or.inr paid⟩
    obtain ⟨j,nobody⟩ := source graph cover nonempty
    have payments : ∀ i, value U (rho i) (kappa i) (Y j) ≤
        value U (rho i) (kappa i) (Y i) := fun i => Int.le_of_not_gt (nobody i)
    have ordinary : (Y j).c = 0 := by
      by_cases isC : 0 < (Y j).c
      · obtain ⟨ha,hb,hc'⟩ := steps.fixedC hc j isC
        exfalso
        apply paid
        intro i
        have hp := payments i
        unfold value at hp ⊢
        rw [ha,hb,hc',Int.zero_mul,Int.one_mul] at hp
        omega
      · have h := (steps.valid j).2.2
        omega
    have next := Progress.ordinary_append uniq cover steps.valid steps.fair slopes ordinary payments
    have entry := steps.compose next
    obtain ⟨Z,left,hleft,done,halt⟩ :=
      ih _ entry.valid entry.fair (entry.fixedC hc)
    refine ⟨Z,left,by omega,?_,halt⟩
    rw [show (fuel.succ:Int)-left = (0+1)+((fuel:Int)-left) by omega]
    exact entry.compose done

end Return


namespace Return

variable {ι γ : Type}

/-- A deletion at a position with fewer than the allowed number of B
copies is bounded by the corresponding deletion at its cap. -/
theorem safe_prefix {U rho kappa own bonus cap : Int} {X : Slot}
    (hr : 0 ≤ rho) (le : bonus ≤ cap)
    (paid : safe U rho kappa own (X.addB cap)) :
    safe U rho kappa own (X.addB bonus) := by
  have h := Int.mul_le_mul_of_nonneg_right le hr
  unfold safe at *
  rw [add_value] at paid ⊢
  simp only [Slot.addB] at paid ⊢
  omega

/-- The initial conditions of the last incomplete layer after the C
positions and bare uppers have received their gifts. No whole-C payment
by F is assumed. -/
structure Pending (ι γ : Type) where
  U : Int
  M : Int
  q : Int
  b : Int
  y : Int
  D : ι
  rho : ι → Int
  kappa : ι → Int
  S : ι → Int
  X : ι → Slot
  valid : ∀ i, (X i).valid
  unit_pos : 0 < U
  q_nonneg : 0 ≤ q
  q_bound : q+1 ≤ M-1
  slopes : ∀ i, 0 < rho i ∧ rho i ≤ U
  surplus : ∀ i, 0 ≤ S i
  actual : ∀ i, (M-1)*U+S i ≤ value U (rho i) (kappa i) (X i)
  history : ∀ i, (M-1)*U+S i ≤ kappa i ∨
    (S i = 0 ∧ (i = D ∨ (M-1)*U+rho i ≤ value U (rho i) (kappa i) (X i)))
  designated : b*U ≤ y*rho D
  designated_del : ∀ i, (y-1)*rho i ≤ b*U+S i
  bare : sameC (q+1) X
  ordinary : ∀ i, (X i).c = 0 →
    (X i).a ≤ M ∧ (M-1 ≤ (X i).a ∨ ((X i).a = M-1-b ∧ y ≤ (X i).b))
  rhoG : γ → Int
  kappaG : γ → Int
  core : γ → Slot
  u : Int
  ell : Int
  core_valid : ∀ i, (core i).valid
  slopesG : ∀ i, U ≤ rhoG i
  base : ∀ j, ((core j).c = 0 ∧ 1 ≤ (core j).b ∧
      u ≤ (core j).b ∧ (core j).a+(core j).b ≤ M+ell) ∨
      ((core j).c = 1 ∧ (core j).a = 0 ∧ (core j).b = 0)
  core_floor : ∀ i, 0 ≤ value U (rhoG i) (kappaG i) (core i) ∧
      kappaG i ≤ value U (rhoG i) (kappaG i) (core i)
  core_fair : ∀ i j, safe U (rhoG i) (kappaG i)
    (value U (rhoG i) (kappaG i) (core i)) (core j)
  cap : ∀ i, (ell+1)*U ≤ u*(U-rho i)+S i-q*rho i

namespace Pending

variable (P : Pending ι γ) {F : List ι} {Y : ι → Slot} {spent : Int}

def rowB := Sum.elim P.rho P.rhoG
def rowC := Sum.elim P.kappa P.kappaG

def paidState (advance : Progress F P.U P.rho P.kappa P.X Y spent)
    (paid : payC P.rho P.kappa P.U (P.q+1) Y) : State ι where
  U := P.U
  M := P.M
  q := P.q
  b := P.b
  y := P.y
  D := P.D
  rho := P.rho
  kappa := P.kappa
  S := P.S
  X := Y
  valid := advance.valid
  unit_pos := P.unit_pos
  q_nonneg := P.q_nonneg
  q_bound := P.q_bound
  slopes := P.slopes
  surplus := P.surplus
  actual i := Int.le_trans (P.actual i) (advance.improve i)
  payment := paid
  history i := by
    rcases P.history i with hc | ⟨hz,hd | hw⟩
    · exact Or.inl hc
    · exact Or.inr ⟨hz,Or.inl hd⟩
    · exact Or.inr ⟨hz,Or.inr (Int.le_trans hw (advance.improve i))⟩
  designated := P.designated
  designated_del := P.designated_del
  bare := advance.fixedC P.bare
  ordinary i := by
    obtain ⟨j,d,hd,_,_,eq⟩ := advance.targets i
    intro hc
    rw [eq] at hc ⊢
    have h := P.ordinary j hc
    simp only [Slot.addB]
    omega
  old := advance.fair

def paidOuter (advance : Progress F P.U P.rho P.kappa P.X Y spent)
    (paid : payC P.rho P.kappa P.U (P.q+1) Y) :
    Outer (P.paidState advance paid) γ where
  rho := P.rhoG
  kappa := P.kappaG
  core := P.core
  u := P.u
  ell := P.ell
  core_valid := P.core_valid
  slopes := P.slopesG
  base := P.base
  core_floor := P.core_floor
  core_fair := P.core_fair
  cap := P.cap

variable [DecidableEq γ]

def initialG (waiting : List γ) (i : γ) :=
  (P.core i).addB (if i ∈ waiting then P.q else P.q+1)

def join (waiting : List γ) (Z : ι → Slot) : Sum ι γ → Slot :=
  Sum.elim Z (P.initialG waiting)

def fair (Z : Sum ι γ → Slot) := inside P.U P.rowB P.rowC Z

/-- At an ordinary F target, test the G observers just once with all
remaining copies concentrated on that target. -/
def protectedG (waiting : List γ) (fuel : Nat) : Prop :=
  ∀ i j, (P.X j).c = 0 → safe P.U (P.rhoG i) (P.kappaG i)
    (value P.U (P.rhoG i) (P.kappaG i) (P.initialG waiting i))
    ((P.X j).addB fuel)

variable {waiting : List γ} {fuel : Nat}

theorem reached_fair (old : P.fair (P.join waiting P.X))
    (protectedRows : P.protectedG waiting fuel)
    (advance : Progress F P.U P.rho P.kappa P.X Y spent) (budget : spent ≤ fuel) :
    P.fair (P.join waiting Y) := by
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact advance.fair i j
    | inr j => exact safe_raise (advance.improve i) (old (.inl i) (.inr j))
  | inr i =>
    cases j with
    | inr j => exact old (.inr i) (.inr j)
    | inl j =>
      obtain ⟨k,d,_,hcost,hc,hjk⟩ := advance.targets j
      change safe P.U (P.rhoG i) (P.kappaG i)
        (value P.U (P.rhoG i) (P.kappaG i) (P.initialG waiting i)) (Y j)
      rw [hjk]
      by_cases isC : 0 < (P.X k).c
      · rw [hc isC, show (P.X k).addB 0 = P.X k by simp [Slot.addB]]
        exact old (.inr i) (.inl k)
      · have hz : (P.X k).c = 0 := by have := (P.valid k).2.2; omega
        have hρ := P.slopesG i
        have hu := P.unit_pos
        exact safe_prefix (by omega) (by omega) (protectedRows i k hz)

theorem reached_valid (waiting : List γ)
    (advance : Progress F P.U P.rho P.kappa P.X Y spent) :
    ∀ i, (P.join waiting Y i).valid := by
  intro i
  cases i with
  | inl i => exact advance.valid i
  | inr i =>
    have h := P.core_valid i
    have hq := P.q_nonneg
    change (P.initialG waiting i).valid
    simp only [initialG,Slot.addB,Slot.valid]
    refine ⟨h.1,?_,h.2.2⟩
    have := h.2.1
    split <;> omega

theorem reached_stock (waiting : List γ) (A : List γ)
    (advance : Progress F P.U P.rho P.kappa P.X Y spent) :
    Outer.stock F A (P.join waiting Y) Slot.a =
      Outer.stock F A (P.join waiting P.X) Slot.a ∧
    Outer.stock F A (P.join waiting Y) Slot.b =
      Outer.stock F A (P.join waiting P.X) Slot.b + spent ∧
    Outer.stock F A (P.join waiting Y) Slot.c =
      Outer.stock F A (P.join waiting P.X) Slot.c := by
  have ha := advance.massA
  have hb := advance.massB
  have hc := advance.massC
  simp only [measure,Outer.stock,join,Sum.elim_inl,Sum.elim_inr] at ha hb hc ⊢
  omega

/-- The entire last incomplete layer, from the instant the C and bare
upper gifts have been made. This includes both termination by ordinary
source appends and the exceptional return from a group of F agents. -/
theorem finish [DecidableEq ι] {A : List γ}
    (allF : ∀ i, i ∈ F) (allG : ∀ j, j ∈ A) (noF : F.Nodup) (noG : A.Nodup)
    (wait : waiting.Nodup) (old : P.fair (P.join waiting P.X))
    (protectedRows : P.protectedG waiting fuel)
    {L h : Nat} (low : waiting.length ≤ L+h) (count : L+1+h ≤ withB F P.X)
    (short : fuel < waiting.length) :
    ∃ Z : Sum ι γ → Slot,
      (∀ i, (Z i).valid) ∧ P.fair Z ∧
      Outer.stock F A Z Slot.a = Outer.stock F A (P.join waiting P.X) Slot.a ∧
      Outer.stock F A Z Slot.b = Outer.stock F A (P.join waiting P.X) Slot.b + fuel ∧
      Outer.stock F A Z Slot.c = Outer.stock F A (P.join waiting P.X) Slot.c := by
  have inhabited := List.length_pos_iff_exists_mem.mpr ⟨P.D,allF P.D⟩
  have slopes : ∀ i, 0 ≤ P.rho i ∧ P.rho i ≤ P.U :=
    fun i => ⟨Int.le_of_lt (P.slopes i).1,(P.slopes i).2⟩
  have prior : inside P.U P.rho P.kappa P.X := fun i j => old (.inl i) (.inl j)
  obtain ⟨Y,left,hle,advance,stop⟩ :=
    circulate noF allF inhabited slopes fuel P.X P.valid prior P.bare
  have now := P.reached_fair old protectedRows advance (by omega)
  obtain ⟨ha,hb,hc⟩ := P.reached_stock waiting A advance
  rcases stop with done | paid
  · exact ⟨P.join waiting Y,P.reached_valid waiting advance,now,ha,by omega,hc⟩
  · let G := P.paidOuter advance paid
    have seen : G.sees_F waiting := fun i j => now (.inr i) (.inl j)
    have size : L+1+h ≤ withB F Y := Nat.le_trans count advance.owners
    obtain ⟨Z,valid,fair,ca,cb,cc⟩ :=
      G.finish allF allG noF noG wait seen low size left (by omega)
    change Outer.stock F A Z Slot.b = Outer.stock F A (P.join waiting Y) Slot.b + left at cb
    exact ⟨Z,valid,fair,ca.trans ha,by omega,cc.trans hc⟩

end Pending
end Return


/-! ## From a second-crossing bid to the physical deletion caps -/

namespace Return

/-- A unified cap on the three ordinary F slot shapes. The spare copies
may all be concentrated on the same target in this test. -/
def ordinaryCap (M r b y extra : Int) (X : Slot) : Prop :=
  (X.a = M-1-b ∧ X.b+extra ≤ r-1) ∨
  (X.a = M-1 ∧ X.b+extra ≤ r-y) ∨
  (X.a = M ∧ X.b+extra ≤ r-y-1)

theorem cap_size {M r b y extra : Int} {X : Slot}
    (hy : b+1 ≤ y) (hb : 0 ≤ b) (cap : ordinaryCap M r b y extra X) :
    X.b+extra ≤ r ∧ X.a+(X.b+extra) ≤ M+r-b-2 := by
  unfold ordinaryCap at cap
  omega

/-- A G observer with the weak bid bound pays every ordinary F deletion
under the cardinality cap. Both B and A deletions are checked, even
when the largest remainder comes from the more expensive B copies. -/
theorem g_observer {M r b U rho kappa S own extra : Int} {X : Slot}
    (Upos : 0 < U) (slope : U ≤ rho) (ordinary : X.c = 0)
    (bid : r*rho-S ≤ (b+2)*U) (floor : (M-1)*U+S ≤ own)
    (limit : X.b+extra ≤ r) (card : X.a+(X.b+extra) ≤ M+r-b-2) :
    safe U rho kappa own (X.addB extra) := by
  have hl := Int.mul_le_mul_of_nonneg_left slope (show 0 ≤ r-(X.b+extra) by omega)
  have hc := Int.mul_le_mul_of_nonneg_right card (show 0 ≤ U by omega)
  rw [Int.sub_mul,Int.sub_mul] at hl
  rw [Int.add_mul X.a, Int.sub_mul, Int.sub_mul, Int.add_mul M r U] at hc
  rw [Int.add_mul] at bid
  rw [Int.sub_mul,Int.one_mul] at floor
  unfold safe value
  simp only [Slot.addB,ordinary,Int.zero_mul]
  omega

namespace Pending

variable {ι γ : Type} (P : Pending ι γ) [DecidableEq γ] {B : Bid}
variable {r n s L : Int} {fuel : Nat} {waiting : List γ}

/-- The physical shape and the weak G bound supply the protected G
observers needed for the final ordinary-source procedure. -/
theorem protection (scale : B.unit = P.U)
    (cross : B.Second r n s P.b L) (chosen : Bid.Designated B r P.b P.y)
    (SG : γ → Int)
    (weak : ∀ i, r*P.rhoG i-SG i ≤ P.U + B.H (r-1))
    (floor : ∀ i, (P.M-1)*P.U+SG i ≤
        value P.U (P.rhoG i) (P.kappaG i) (P.initialG waiting i))
    (caps : ∀ j, (P.X j).c = 0 → ordinaryCap P.M r P.b P.y fuel (P.X j)) :
    P.protectedG waiting fuel := by
  intro i j ordinary
  obtain ⟨size,card⟩ := cap_size chosen.enough cross.b_nonneg (caps j ordinary)
  have upper := cross.right
  rw [scale,Int.add_mul,Int.one_mul] at upper
  have bid := weak i
  apply g_observer P.unit_pos (P.slopesG i) ordinary _ (floor i) size card
  rw [Int.add_mul]
  omega

/-- A corollary of the terminal proof using exactly the physical
upper bounds of Section 5. It does not assume that the first source
in F is eligible for a change or that C is already affordable. -/
theorem finish_at_bid [DecidableEq ι] {F : List ι} {A : List γ}
    (allF : ∀ i, i ∈ F) (allG : ∀ j, j ∈ A) (noF : F.Nodup) (noG : A.Nodup)
    (wait : waiting.Nodup) (old : P.fair (P.join waiting P.X))
    (scale : B.unit = P.U)
    (cross : B.Second r n s P.b L) (chosen : Bid.Designated B r P.b P.y)
    (SG : γ → Int)
    (weak : ∀ i, r*P.rhoG i-SG i ≤ P.U+B.H (r-1))
    (floor : ∀ i, (P.M-1)*P.U+SG i ≤
      value P.U (P.rhoG i) (P.kappaG i) (P.initialG waiting i))
    (caps : ∀ j, (P.X j).c = 0 → ordinaryCap P.M r P.b P.y fuel (P.X j))
    {remainingLow h : Nat} (low : waiting.length ≤ remainingLow+h)
    (count : remainingLow+1+h ≤ withB F P.X)
    (short : fuel < waiting.length) :
    ∃ Z : Sum ι γ → Slot, (∀ i, (Z i).valid) ∧ P.fair Z ∧
      Outer.stock F A Z Slot.a = Outer.stock F A (P.join waiting P.X) Slot.a ∧
      Outer.stock F A Z Slot.b = Outer.stock F A (P.join waiting P.X) Slot.b + fuel ∧
      Outer.stock F A Z Slot.c = Outer.stock F A (P.join waiting P.X) Slot.c := by
  apply P.finish allF allG noF noG wait old _ low count short
  exact P.protection scale cross chosen SG weak floor caps

end Pending
end Return

end EFX.Crossing
