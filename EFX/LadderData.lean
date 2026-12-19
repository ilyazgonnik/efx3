import EFX.Ladder

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


def net (_ : P.Ladder q t h X i j r a p d) (u : ι) := P.surplus q t h u +
  if u ∈ P.G ∧ X u = some false then a else 0
def charge (_ : P.Ladder q t h X i j r a p d) (u : ι) := if X u = some false then (q : ℝ) - a else q+t
def gset (_ : P.Ladder q t h X i j r a p d) := P.G \ owners X
def fset (_ : P.Ladder q t h X i j r a p d) := P.Gᶜ \ owners X
def gamma (_ : P.Ladder q t h X i j r a p d) := (p-1)/((r : ℝ)-1)
def height (L : P.Ladder q t h X i j r a p d) := ⌊(r : ℝ) * L.gamma⌋₊
def omega (L : P.Ladder q t h X i j r a p d) := p - 1 - (L.height : ℝ)
def extras (L : P.Ladder q t h X i j r a p d) (x : ℝ) := ∑ k ∈ L.gset, ⌈x - L.charge k⌉₊
def start (L : P.Ladder q t h X i j r a p d) := (L.fset.card-1)*q + ⌈(q : ℝ)-a-p⌉₊
def finalA (L : P.Ladder q t h X i j r a p d) := (L.fset.card-1)*⌈h⌉₊ + ⌈h-p⌉₊ + L.extras h
def lastA (L : P.Ladder q t h X i j r a p d) := L.fset.card*⌊h⌋₊ - (L.height+1) + L.extras h
def endA (L : P.Ladder q t h X i j r a p d) := if 2 ≤ L.fset.card ∧ h-(⌊h⌋₊ : ℝ) < L.omega
    then L.lastA else L.finalA
def countB (_ : P.Ladder q t h X i j r a p d) (u : ι) := q + Dense.flag (uppers X) u

include L
variable {u : ι}

theorem two : (2 : ℝ) ≤ r := by exact_mod_cast L.many
theorem less : (0 : ℝ) < r-1 := by linarith only [L.two]
theorem atLeast : (r : ℝ) ≤ q := by exact_mod_cast L.bound
theorem nonempty : j ∈ L.fset := by simp [fset,L.outside,L.ordinary]
theorem cardpos : 0 < L.fset.card := Finset.card_pos.mpr ⟨j,L.nonempty⟩

omit L in
theorem outer (_L : P.Ladder q t h X i j r a p d) (e : u ∉ P.G) : P.rho u ≤ 1 :=
  (P.rho_le u).trans (P.outside e).le
omit L in
theorem inner (_L : P.Ladder q t h X i j r a p d) (e : u ∈ P.G) : 1 ≤ P.rho u := by rw [P.rho_in e]; exact P.one_R _
theorem outside_net (e : u ∉ P.G) : L.net u = P.surplus q t h u := by simp [net,e]
theorem inside_net (e : u ∈ P.G) :
    L.net u = P.surplus q t h u + if X u = some false then a else 0 := by simp [net,e]
theorem net_nn (u : ι) : 0 ≤ L.net u := by
  apply add_nonneg (P.surplus_nn q t h u)
  split; exact L.disc; exact le_rfl

theorem F (e : u ∉ P.G) : ((r : ℝ)-1)*P.rho u + 1 ≤ p + L.net u := by
  rw [L.outside_net e]
  have a₀ := L.top u e
  rw [mixedBid,P.outside e] at a₀
  linarith

theorem donor_eq : ((r : ℝ)-1)*P.rho d + 1 = p + L.net d := by
  rw [L.outside_net L.donor]
  have a₀ := L.price
  rw [mixedBid,P.outside L.donor] at a₀
  linarith

theorem G (e : u ∈ P.G) : (r : ℝ)*P.rho u ≤ p + L.net u := by
  rw [L.inside_net e]
  have a₀ := L.insideTop u e
  rw [mixedBid,← P.rho_in e] at a₀
  linarith

theorem fzero (e : u ∈ L.fset) : L.net u = 0 := by
  obtain ⟨f,ne⟩ := Finset.mem_sdiff.mp e
  have out := Finset.mem_compl.mp f
  have c := L.choice u
  have low : X u = some false := by
    cases he : X u with
    | none => exact (ne ((mem_owners X u).mpr he)).elim
    | some z =>
      cases z
      · rfl
      · rw [he,allowed] at c
        exact (out c.2.2).elim
  rw [low] at c
  simp [L.outside_net out,lower_eq c,P.outside out]

theorem first : 1 < p := by
  have le := L.F L.outside
  rw [L.fzero L.nonempty] at le
  linarith only [le,mul_pos L.less (P.rho_pos j)]

theorem gamma_eq : ((r : ℝ)-1)*L.gamma = p-1 :=
  mul_div_cancel₀ _ L.less.ne'

theorem gpos : 0 < L.gamma := div_pos (sub_pos.mpr L.first) L.less

theorem maximum (e : u ∈ L.fset) : P.rho u ≤ L.gamma := by
  have b := L.F (Finset.mem_compl.mp (Finset.mem_sdiff.mp e).1)
  rw [L.fzero e] at b
  apply le_of_mul_le_mul_left _ L.less
  rw [L.gamma_eq]
  linarith

theorem gamma_rho : L.gamma ≤ P.rho d := by
  apply le_of_mul_le_mul_left _ L.less
  rw [L.gamma_eq]
  linarith only [L.donor_eq,L.net_nn d]

theorem gone : L.gamma ≤ 1 := L.gamma_rho.trans (L.outer L.donor)

theorem bounds : (L.height : ℝ) ≤ (r : ℝ)*L.gamma ∧
    (r : ℝ)*L.gamma < L.height+1 :=
  ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) L.gpos.le),Nat.lt_floor_add_one _⟩

theorem phase : 0 ≤ L.omega + L.gamma ∧ L.omega + L.gamma < 1 := by
  unfold omega
  constructor <;> linarith only [L.bounds.1,L.bounds.2,L.gamma_eq]

theorem p_eq : p = L.height + 1 + L.omega := by unfold omega; ring

theorem floorQ : p ≤ (q : ℝ)-a := by linarith only [L.save,L.atLeast]
theorem hq : (q : ℝ) ≤ h := L.toEvent.book.base_le
theorem qh : (q : ℝ) - a ≤ h := by linarith only [L.disc,L.hq]

theorem paidG (e : u ∈ P.G) : (q : ℝ)*P.rho u ≤ (q : ℝ)-a + L.net u := by
  rw [L.inside_net e]
  by_cases w : X u = some false
  · rw [if_pos w,P.rho_in e]
    linarith only [P.surplusB q t h u]
  rw [if_neg w]
  linarith only [L.slack u e w]

theorem gnorm (e : u ∈ L.gset) :
    (L.countB u : ℝ) * P.rho u = L.charge u + L.net u := by
  obtain ⟨g,ne⟩ := Finset.mem_sdiff.mp e
  have c := L.choice u
  rw [P.rho_in g,L.inside_net g]
  cases he : X u with
  | none => exact (ne ((mem_owners X u).mpr he)).elim
  | some z =>
    cases z
    · rw [he] at c
      simp [countB,charge,Dense.flag,he,lower_eq c]; ring
    · rw [he] at c
      simp [countB,charge,Dense.flag,he,upper_eq c]

theorem lowerF (e : u ∉ P.G) :
    1 + ((q : ℝ)-1)*P.rho u ≤ (q : ℝ)-a + L.net u := by
  have g := mul_nonneg (sub_nonneg.mpr L.atLeast) (sub_nonneg.mpr (L.outer e))
  linarith only [L.save,L.F e,g]

theorem paidF (e : u ∉ P.G) : (q : ℝ)*P.rho u ≤ (q : ℝ)-a + L.net u := by
  linarith only [L.lowerF e,L.outer e]

theorem paid (u : ι) : (q : ℝ)*P.rho u ≤ (q : ℝ)-a + L.net u := by
  by_cases g : u ∈ P.G
  · exact L.paidG g
  exact L.paidF g

theorem title (e : X u = none) : P.K u = h + L.net u := by
  have c := L.choice u
  rw [e] at c
  simp [net,e,title_eq c,add_comm h]

theorem pivot : P.K j = h + L.net j := by rw [L.fzero L.nonempty,add_zero,L.tie]


end Ladder
end EFX.Board
