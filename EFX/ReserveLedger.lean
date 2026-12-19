import EFX.ReserveSlot
import EFX.Phantom

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

def ledger (q : ℕ) (Y : ι → Slot) : Bundle := supply (Slot.load q ∘ Y)
def entries (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (l : ι) :=
  P.standard q t h l (X l)

theorem ledger_change (q : ℕ) (Y : ι → Slot) (a : ι) (w : Slot) :
    ledger q (Function.update Y a w) + (Y a).load q =
      ledger q Y + w.load q := by
  have eq : Slot.load q ∘ Function.update Y a w =
      Function.update (Slot.load q ∘ Y) a (w.load q) := by
    funext i
    by_cases e : i = a
    · subst i; simp
    · simp [e]
  rw [ledger,eq]
  exact supply_change _ _ _

omit [DecidableEq ι] in
theorem Supported.solve [Nonempty ι] {Y : ι → Slot}
    (ok : ∀ i, P.Supported q t h i (Y i))
    (budget : ledger q Y 0 ≤ P.s 0)
    (b : ledger q Y 1 = P.s 1) (c : ledger q Y 2 = P.s 2) : Solvable P.v P.s := by
  let A : Allocation ι := Slot.goods ∘ Y
  let f : ι → ℝ := Slot.cost ∘ Y
  have money : Prices P.v A 0 f := by
    intro i j p hp
    have e := (ok j).ask i p hp
    change value (P.v i) (Y j).goods + P.v i 0 ≤ value (P.v i) (Y i).goods +
      P.v i p + ((Y j).cost - (Y i).cost)*P.v i 0
    rw [(ok i).own]
    linarith only [e]
  have tab : ledger q Y = supply A + parcel (∑ a, due f q a) 0 :=
    padded_amount A 0 (due f q)
  rw [tab,Pi.add_apply,parcel,if_pos rfl] at budget
  rw [tab] at b c
  have exactStock (p : Good) (ne : p ≠ 0) : supply A p = P.s p := by
    have cover : ∀ p : Good, p = 0 ∨ p = 1 ∨ p = 2 := by decide
    rcases cover p with e|e|e
    · exact (ne e).elim
    · rw [e]; simpa [parcel] using b
    · rw [e]; simpa [parcel] using c
  have old (a u : ι) (p : Good) (hp : 0 < A u p) :
      value (P.v a) (erase (A u) p) ≤ value (P.v a) (padded A 0 (due f q) a) := by
    refine le_trans ((ok u).base a p hp) ?_
    rw [padded_value,show A a = (Y a).goods from rfl,(ok a).own]
    have g := due_pays f q a
    change (q : ℝ) ≤ (Y a).cost + (due f q a : ℝ) at g
    have r : (q : ℝ)*P.R a ≤ (Y a).cost + P.surplus q t h a + due f q a := by
      linarith only [P.surplusB q t h a,g]
    have z := mul_le_mul_of_nonneg_right r (P.pos a 0).le
    rwa [mul_assoc,P.Rc,add_mul] at z
  obtain ⟨Z,c,fair,_⟩ := money.finish (positive_nonnegative P.pos) q P.s old budget exactStock
  exact ⟨Z,c,fair⟩

theorem load_title (le : (q : ℝ) ≤ h) :
    Slot.load q ⟨single 2,h⟩ = single 2 := by
  simp [Slot.load,Nat.ceil_eq_zero.mpr (sub_nonpos.mpr le)]

theorem load_base (q : ℕ) :
    Slot.load q ⟨parcel q 1,q⟩ = parcel q 1 := by simp [Slot.load]

theorem load_upper (le : 1 ≤ t) (q : ℕ) :
    Slot.load q ⟨parcel (q+1) 1,(q : ℝ)+t⟩ = parcel (q+1) 1 := by
  have e : ⌈(q : ℝ) - (q+t)⌉₊ = 0 := Nat.ceil_eq_zero.mpr (by linarith)
  simp only [Slot.load,e,parcel_zero,add_zero]

theorem load_out (q : ℕ) : Slot.load q ⟨0,0⟩ = parcel q 0 := by simp [Slot.load]

namespace Book
variable (H : P.Book q t h X r)
include H

theorem entry_ok (a : ι) : P.Supported q t h a (P.entries q t h X a) :=
  H.standard_ok (H.choice a)

theorem inventory : ledger q (P.entries q t h X) 0 = q*(P.Gᶜ \ owners X).card ∧
    ledger q (P.entries q t h X) 1 + r = P.s 1 ∧
    ledger q (P.entries q t h X) 2 = P.s 2 := by
  have eq : Slot.load q ∘ P.entries q t h X = P.cargo q X := by
    funext a
    have b := H.choice a
    cases e : X a with
    | none =>
      simpa [entries,e,standard,cargo,Sweep.lot] using load_title H.base_le
    | some y =>
      cases y
      · by_cases g : a ∈ P.G
        · simpa [entries,e,standard,cargo,Sweep.lot,flag,g] using load_base q
        · simpa [entries,e,standard,cargo,Sweep.lot,g] using load_out q
      · rw [e,allowed] at b
        simpa [entries,e,standard,cargo,Sweep.lot,flag,b.2.2] using load_upper H.premium q
  rw [ledger,eq]
  exact ⟨H.hit.countA,by rw [cargo,H.hit.stockB]; exact H.stock.symm,H.hit.stockC⟩

end Book
end EFX.Board
