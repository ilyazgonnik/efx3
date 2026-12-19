import EFX.SlotBill

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

structure Repriced (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (m a : ℝ) (w l : ι) (T : ι → Slot) : Prop
    extends P.GSwitch q t h X i j r m a w l where
  special : T w = bareMixed r m
  rest : ∀ b, b ≠ w → P.Supported q t h b (T b)
  forms : ∀ b, b ≠ w → (T b).normal q
  basic : ∀ b, P.lowerRole X b → T b = ⟨parcel q 1,q⟩
  A : ledger q T 0 = P.threshold q X m
  B : ledger q T 1 = P.s 1
  C : ledger q T 2 = P.s 2

theorem GSwitch.plan (H : P.GSwitch q t h X i j r m a w l) :
    ∃ T, P.Repriced q t h X i j r m a w l T := by
  obtain ⟨Y,L⟩ := H.toEvent.vacant H.group H.many
  rw [useCount,if_neg H.out] at L
  let c : Slot := ⟨single 2,h⟩
  let T := twice Y w (bareMixed r m) j c
  have jw : j ≠ w := fun e => H.outside (e.symm ▸ H.group)
  have wc : T w = bareMixed r m := by simp [T,twice,jw.symm]
  have jc : T j = c := by simp [T,twice]
  have fixed (b : ι) (nw : b ≠ w) (nj : b ≠ j) : T b = Y b := by simp [T,twice,nj,nw]
  have support (b : ι) (nw : b ≠ w) : P.Supported q t h b (T b) := by
    by_cases nj : b = j
    · subst b; rw [jc]; exact H.toEvent.pivotC
    rw [fixed b nw nj]; exact L.stable b nw
  have form (b : ι) (nw : b ≠ w) : (T b).normal q := by
    by_cases nj : b = j
    · subst b; rw [jc]; exact Or.inl H.toEvent.book.base_le
    rw [fixed b nw nj]; exact L.shapes H.toEvent.book b nw
  have basic (b : ι) (lo : P.lowerRole X b) : T b = ⟨parcel q 1,q⟩ := by
    have nw : b ≠ w := by intro eq; subst b; exact H.out lo.2
    have nj : b ≠ j := by intro eq; subst b; exact H.outside lo.1
    rw [fixed b nw nj]; exact L.lower b nw lo
  have sum := ledger_pair q Y (bareMixed r m) c jw
  rw [L.empty,L.title,load_out,load_title H.toEvent.book.base_le] at sum
  have eq (p : Good) :
      ledger q T p + single 2 p + parcel q 0 p =
      ledger q Y p + (bareMixed r m).load q p + single 2 p := congrFun sum p
  have e := eq 0
  have f := eq 1
  have u := eq 2
  simp [bareMixed,Slot.load,parcel,single,L.A] at e f u
  refine ⟨T,H,wc,support,form,basic,?_,f.trans L.B,u.trans L.C⟩
  have count : q*((P.Gᶜ \ owners X).card-1)+q = q*(P.Gᶜ \ owners X).card := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel
      (Finset.card_pos.mpr H.toEvent.book.openF)]
  unfold threshold
  omega

def reduced (P : Board ι) (q : ℕ) (X : ι → Jump.Pick) (a : ℝ) (w : ι)
    (T : ι → Slot) (b : ι) :=
  (T b).level q - if b = w then a else P.credit X a b

def deal (q : ℕ) (w l : ι) (T : ι → Slot) : Allocation ι :=
  fun b => (T (Equiv.swap w l b)).load q

theorem deal_stock (q : ℕ) (w l : ι) (T : ι → Slot) :
    supply (deal q w l T) = ledger q T := by
  funext p
  exact Equiv.sum_comp (Equiv.swap w l) (fun b => (T b).load q p)

end EFX.Board
