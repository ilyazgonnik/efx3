import EFX.Vacancy

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

def threshold (P : Board ι) (q : ℕ) (X : ι → Jump.Pick) (b : ℝ) :=
  q*((P.Gᶜ \ owners X).card-1) + ⌈(q : ℝ)-b⌉₊

structure MatchG (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (r : ℕ) (l : ι) (z : ℕ) : Prop where
  group : l ∈ P.G
  amount : useCount (X l) r = z
  best : ∀ a, P.mixedBid q t h z a ≤ P.mixedBid q t h z l

variable {l : ι} {z : ℕ}

omit [DecidableEq ι] in
theorem MatchG.range (M : P.MatchG q t h X r l z) (many : 2 ≤ r) : 0 < z ∧ z ≤ r := by
  rw [← M.amount,useCount]
  split <;> omega

theorem Event.reserve (E : P.Event q t h X i j r) (many : 2 ≤ r)
    (M : P.MatchG q t h X r l z)
    (paid : P.threshold q X (P.mixedBid q t h z l) ≤ P.s 0) : Solvable P.v P.s := by
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨Y,L⟩ := E.vacant M.group many
  rw [M.amount] at L
  let w : Slot := ⟨parcel z 1,P.mixedBid q t h z l⟩
  let c : Slot := ⟨single 2,h⟩
  have jl : j ≠ l := fun e => E.outside (e.symm ▸ M.group)
  have ok (a : ι) : P.Supported q t h a (twice Y l w j c a) := by
    unfold twice
    by_cases aj : a = j
    · subst a; rw [Function.update_self]; exact E.pivotC
    rw [Function.update_of_ne aj]
    by_cases al : a = l
    · subst a; rw [Function.update_self]
      exact mixedSlot (M.range many).1 ((M.range many).2.trans E.bound) M.group M.best
    rw [Function.update_of_ne al]
    exact L.stable a al
  have sum := ledger_pair q Y w c jl
  rw [L.empty,L.title,load_out,load_title E.book.base_le] at sum
  apply Supported.solve ok
  · have m := congrFun sum 0
    simp only [Pi.add_apply,L.A,w,Slot.load] at m
    simp [parcel,single] at m
    have count : q*((P.Gᶜ \ owners X).card-1)+q = q*(P.Gᶜ \ owners X).card := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Finset.card_pos.mpr E.book.openF)]
    unfold threshold at paid
    unfold w
    omega
  · have m := congrFun sum 1
    simp [w,Slot.load,parcel,single] at m
    unfold w
    exact m.trans L.B
  · have m := congrFun sum 2
    simp [w,Slot.load,parcel,single] at m
    unfold w
    exact m.trans L.C

theorem Event.g_high (E : P.Event q t h X i j r) (many : 2 ≤ r)
    (M : P.MatchG q t h X r l z)
    (paid : q*(P.Gᶜ \ owners X).card ≤ P.s 0) : Solvable P.v P.s := by
  apply E.reserve many M
  have nn := zero_le_one.trans ((E.pivotB (M.range many).1).trans (M.best j))
  have cost : ⌈(q : ℝ)-P.mixedBid q t h z l⌉₊ ≤ q := Nat.ceil_le.mpr (by linarith)
  apply le_trans (Nat.add_le_add_left cost _)
  rwa [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Finset.card_pos.mpr E.book.openF)]

end EFX.Board
