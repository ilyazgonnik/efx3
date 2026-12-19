import EFX.RoundedSale
import EFX.RoundedBasis
import EFX.RoundedDesk

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a p : ℝ} {w l d : ι}

namespace RoundFill
variable {T : ι → Slot}

structure Plan (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (m a : ℝ) (w l : ι) (T : ι → Slot) : Prop
    extends Sale P q t h X i j r m a w l, Scheme P q t h X r m w T

def post (w l : ι) (T : ι → Slot) (b : ι) := (T (Equiv.swap w l b)).goods
def fee (P : Board ι) (X : ι → Jump.Pick) (a : ℝ) (w l : ι) (T : ι → Slot) (b : ι) :=
  let c := Equiv.swap w l b
  (T c).cost - if c = w then a else P.credit X a c

namespace Plan
variable (H : Plan P q t h X i j r m a w l T)
include H

theorem paid (b : ι) : (q:ℝ)*P.rho b ≤ q-a + P.funded q t h X a b := by
  rw [funded,credit]
  by_cases low : P.lowerRole X b
  · rw [if_pos low,P.rho_in low.1]
    linarith only [P.surplusB q t h b]
  rw [if_neg low]
  by_cases g : b ∈ P.G
  · have e := H.slack b g (fun z => low ⟨g,z⟩)
    rw [margin] at e
    linarith only [e]
  have small : (r:ℝ) ≤ q := by exact_mod_cast H.bound
  have gap := mul_le_of_le_one_right (sub_nonneg.mpr small) ((P.rho_le b).trans_eq (P.outside g))
  have b0 := H.bid b
  rw [funded,credit,if_neg low] at b0
  linarith only [gap,b0,H.mass]

theorem basic (b : ι) (bl : P.lowerRole X b) : T b = ⟨parcel q 1,q⟩ :=
  (H.reg b (fun e => H.out (e ▸ bl))).basic bl

theorem chosen : fee P X a w l T l = m-a ∧ post w l T l = parcel r 1 := by
  simp [fee,post,H.special,bareMixed]

theorem own (b : ι) : value (P.v b) (post w l T b) =
    (fee P X a w l T b + P.funded q t h X a b)*P.v b 0 := by
  by_cases bl : b = l
  · subst b
    rw [H.chosen.1,H.chosen.2,value_parcel,← H.buyer,mul_assoc,P.rho_mul]
  by_cases bw : b = w
  · subst b
    have e := H.move bl
    simp only [post,fee,Equiv.swap_apply_left,if_neg (Ne.symm bl),H.basic _ e.1,
      credit,if_pos e.1,value_parcel,← e.2,mul_assoc,P.rho_mul]
  simp only [post,fee,Equiv.swap_apply_of_ne_of_ne bw bl,if_neg bw,(H.stable b bw).own,funded]
  ring

theorem grid (b : ι) (f : b ∉ P.G) (ne : b ≠ l) :
    fee P X a w l T b = 0 ∨ fee P X a w l T b = h := by
  have bw : b ≠ w := by
    rintro rfl
    exact f (H.moveside ne)
  have no : ¬P.lowerRole X b := fun e => f e.1
  simpa only [fee,Equiv.swap_apply_of_ne_of_ne bw ne,if_neg bw,credit,if_neg no,sub_zero]
    using (H.reg b bw).grid f

theorem base (b c : ι) (u : Good) (hu : 0 < post w l T c u) :
    value (P.v b) (erase (post w l T c) u) ≤ (q:ℝ)*P.v b 1 := by
  have shape : post w l T c = single 2 ∨ ∃ n : ℕ, n ≤ q+1 ∧ post w l T c = parcel n 1 := by
    unfold post
    by_cases sw : Equiv.swap w l c = w
    · rw [sw,H.special]
      exact Or.inr ⟨r,H.bound.trans (Nat.le_succ _),rfl⟩
    exact (H.reg _ sw).shape
  rcases shape with e|⟨n,le,e⟩
  · rw [e] at hu ⊢
    have two : u = 2 := by by_contra ne; simp [single,Ne.symm ne] at hu
    rw [two,show erase (single 2) 2 = 0 by funext k; simp [erase],value_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (P.pos _ _).le
  rw [e] at hu ⊢
  have he := value_erase (P.v b) _ _ hu
  have one : u = 1 := by by_contra ne; simp [parcel,Ne.symm ne] at hu
  rw [one,value_parcel] at he
  rw [one]
  have m := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ q+1 by exact_mod_cast le) (P.pos b 1).le
  linarith only [he,m]

theorem upperF (b : ι) (f : b ∉ P.G) :
    ((r:ℝ)-1)*P.rho b + 1 - P.funded q t h X a b ≤ (⌈m-a⌉₊:ℝ) - ((⌈h⌉₊:ℝ)-h) := by
  have e := H.toSale.upper b f
  rw [mixedBid,P.outside f] at e
  rwa [funded,credit,if_neg (fun g => f g.1),add_zero]

end Plan
end RoundFill
end EFX.Board
