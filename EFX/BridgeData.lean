import EFX.BridgeSeed
import EFX.Entry

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

abbrev F (P : Board ι) (X : ι → Jump.Pick) := P.Gᶜ \ owners X
abbrev G (P : Board ι) (X : ι → Jump.Pick) := P.G \ owners X

structure Low (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j d : ι) (r z : ℕ) (v : ℝ) : Prop extends P.Later q t h X i j r where
  winnerF : d ∈ F P X
  quote : P.rho d = v
  top : ∀ l ∈ F P X, P.rho l ≤ v
  generic : ∀ l, P.rho l ≠ 1
  left : 0 < z
  right : z ≤ r
  stockB : P.s 1 = (q+1)*(G P X).card + z
  boundA : (P.s 0 : ℝ)+z*v < q*((F P X).card : ℝ)
  boundBid : ∀ l, (P.s 0 : ℝ)+P.mixedBid q t h z l < q*((F P X).card : ℝ)

variable {m : ℝ}

theorem low_data {Z : Finset ι} {p : ℝ} (I : P.Input Z p)
    (E : P.Later q t h X i j r) (M : P.Peak q t h r m)
    (small : P.s 0 < P.threshold q X m) :
    ∃ d z v, Low P q t h X i j d r z v := by
  have H := E.toEvent.book
  obtain ⟨d,dm,top⟩ := Finset.exists_max_image _ P.rho H.openF
  have de := H.choice d
  obtain ⟨df,dc⟩ := Finset.mem_sdiff.mp dm
  have dg := Finset.mem_compl.mp df
  have dz : P.surplus q t h d = 0 := by
    rcases e : X d with _|b
    · exact (dc ((mem_owners X d).mpr e)).elim
    rw [e] at de
    cases b
    · simp [lower_eq de,P.outside dg]
    · exact (dg de.2.2).elim
  have sq : 0 < (F P X).card := Finset.card_pos.mpr H.openF
  have pre := E.after
  have tail : q*((F P X).card-1) ≤ P.s 0 := by
    exact (Nat.mul_le_mul_right _ (Nat.le_succ q)).trans pre.le
  have diff : (P.s 0 : ℝ) + m < q*((F P X).card : ℝ) := by
    have k : P.s 0 - q*((F P X).card-1) < ⌈(q : ℝ)-m⌉₊ := by
      change P.s 0 < q*((F P X).card-1) + _ at small
      omega
    have ne := Nat.lt_ceil.mp k
    rw [Nat.cast_sub tail,Nat.cast_mul,Nat.cast_sub sq,Nat.cast_one] at ne
    linarith
  have suf : (P.s 0 : ℝ) + r*P.rho d < q*((F P X).card : ℝ) := by
    have l := M.best d
    rw [mixedBid,P.outside dg,dz] at l
    linarith only [l,diff,(P.rho_le d).trans (P.outside dg).le]
  have ma : P.s 0 < q*(F P X).card := by
    have l : (P.s 0 : ℝ) < q*((F P X).card : ℝ) :=
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg r) (P.rho_pos d).le)).trans_lt suf
    exact_mod_cast l
  have mb : (q+1)*(G P X).card < P.s 1 := by
    by_contra! a
    have k := E.before 0 (by simpa using a)
    simp only [zero_mul,add_zero,Nat.succ_mul] at k
    change q*(F P X).card + _ ≤ _ at k
    omega
  let z := P.s 1 - (q+1)*(G P X).card
  have zr : z ≤ r := by
    unfold z
    rw [E.stock,Nat.succ_mul]
    have l := Finset.card_le_card H.hit.extra
    unfold G
    omega
  have zle : (z : ℝ) ≤ r := by exact_mod_cast zr
  refine ⟨d,z,P.rho d,E,dm,rfl,top,?_,Nat.sub_pos_of_lt mb,zr,
    (Nat.add_sub_of_le mb.le).symm,?_,?_⟩
  · intro l eq
    have k := P.rho_mul l
    rw [eq,one_mul] at k
    exact I.distinct l (by decide : (0 : Good) ≠ 1) k
  · exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right zle (P.rho_pos d).le)) suf
  intro l
  have k := M.best l
  unfold mixedBid at k ⊢
  linarith only [diff,k,mul_le_mul_of_nonneg_right zle (P.rho_pos l).le]

namespace Low
variable (U : Low P q t h X i j d r z v)
include U

theorem vpos : 0 < v := U.quote ▸ P.rho_pos d
theorem vlt : v < 1 := by
  have g := Finset.mem_compl.mp (Finset.mem_sdiff.mp U.winnerF).1
  rw [← U.quote]
  exact lt_of_le_of_ne ((P.rho_le d).trans (P.outside g).le) (U.generic d)
theorem zq : z ≤ q := U.right.trans U.bound
theorem num : 0 < (F P X).card := Finset.card_pos.mpr ⟨_,U.winnerF⟩
theorem manyA : (q+1)*((F P X).card-1) < P.s 0 := U.after
theorem quota : (owners X).card = P.s 2 := (c_count X).symm.trans U.copies

end Low

end EFX.Board.Bridge
