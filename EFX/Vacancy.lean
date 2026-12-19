import EFX.ReserveLedger

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

def twice (Y : ι → Slot) (i : ι) (u : Slot) (j : ι) (w : Slot) :=
  Function.update (Function.update Y i u) j w

theorem ledger_pair (q : ℕ) (Y : ι → Slot) (u w : Slot) (ne : j ≠ i) :
    ledger q (twice Y i u j w) + (Y i).load q + (Y j).load q =
      ledger q Y + u.load q + w.load q := by
  have a := ledger_change q (Function.update Y i u) j w
  rw [Function.update_of_ne ne] at a
  have b := ledger_change q Y i u
  funext p
  have c := congrFun a p
  have d := congrFun b p
  unfold twice
  simp only [Pi.add_apply] at c d ⊢
  omega

def useCount (x : Jump.Pick) (r : ℕ) : ℕ :=
  if x = some false then r-1 else r

/-- Cost of making a G position available for a mixed bundle. The title
in position l is temporary and need not be optimal for l. -/
structure Vacant (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (j l : ι) (z : ℕ) (Y : ι → Slot) : Prop where
  stable : ∀ a, a ≠ l → P.Supported q t h a (Y a)
  source : ∀ a, a ≠ l → Y a = P.entries q t h X a ∨
    (X a = none ∧ a ∈ P.G ∧ Y a = ⟨parcel (q+1) 1,(q : ℝ)+t⟩)
  empty : Y j = ⟨0,0⟩
  title : Y l = ⟨single 2,h⟩
  A : ledger q Y 0 = q*(P.Gᶜ \ owners X).card
  B : ledger q Y 1 + z = P.s 1
  C : ledger q Y 2 = P.s 2

namespace Event
variable (E : P.Event q t h X i j r)
include E

theorem vacant {l : ι} (g : l ∈ P.G) (many : 2 ≤ r) :
    ∃ Y, P.Vacant q t h X j l (useCount (X l) r) Y := by
  let W := P.entries q t h X
  have H := E.book
  have f : W j = ⟨0,0⟩ := by simp [W,entries,E.ordinary,standard,E.outside]
  have title : W i = ⟨single 2,h⟩ := by simp [W,entries,E.winner,standard]
  obtain ⟨a,b,c⟩ := H.inventory
  change ledger q W 0 = _ at a
  change ledger q W 1 + r = _ at b
  change ledger q W 2 = _ at c
  by_cases cl : X l = none
  · rw [cl]
    refine ⟨W,fun x _ => H.entry_ok x,fun _ _ => Or.inl rfl,f,?_,a,b,c⟩
    simp [W,entries,cl,standard]
  have li : l ≠ i := by intro h; subst l; exact cl E.winner
  have ji : j ≠ i := fun e => E.outside (e.symm ▸ E.inside)
  have jl : j ≠ l := fun e => E.outside (e.symm ▸ g)
  let u : Slot := ⟨parcel (q+1) 1,(q : ℝ)+t⟩
  let v : Slot := ⟨single 2,h⟩
  let Y := twice W i u l v
  have new : P.Supported q t h i u := by
    simpa [standard,E.inside,u] using H.standard_ok E.trade
  have stable (x : ι) (ne : x ≠ l) : P.Supported q t h x (Y x) := by
    rw [show Y x = Function.update W i u x from Function.update_of_ne ne _ _]
    by_cases e : x = i
    · subst x; rw [Function.update_self]; exact new
    rw [Function.update_of_ne e]
    exact H.entry_ok x
  have source (x : ι) (ne : x ≠ l) : Y x = P.entries q t h X x ∨
      (X x = none ∧ x ∈ P.G ∧ Y x = ⟨parcel (q+1) 1,(q : ℝ)+t⟩) := by
    rw [show Y x = Function.update W i u x from Function.update_of_ne ne _ _]
    by_cases e : x = i
    · subst x
      exact Or.inr ⟨E.winner,E.inside,Function.update_self _ _ _⟩
    exact Or.inl (Function.update_of_ne e _ _)
  have keep : Y j = ⟨0,0⟩ := by simp [Y,twice,jl,ji,f]
  have vault : Y l = ⟨single 2,h⟩ := by simp [Y,twice,v]
  have sum := ledger_pair q W u v li
  rw [title,load_title H.base_le,
    show u.load q = parcel (q+1) 1 from load_upper H.premium q] at sum
  have e (p : Good) :
      ledger q Y p + single 2 p + (W l).load q p =
        ledger q W p + parcel (q+1) 1 p + single 2 p := congrFun sum p
  have s := e 0
  have m := e 1
  have n := e 2
  obtain ⟨z,zl⟩ := Option.ne_none_iff_exists'.mp cl
  have val : (W l).load q = parcel (if z then q+1 else q) 1 := by
    cases z
    · simpa [W,entries,zl,standard,g] using load_base q
    · simpa [W,entries,zl,standard,g] using load_upper H.premium q
  simp [val,parcel,single] at s m n
  refine ⟨Y,stable,source,keep,vault,by omega,?_,by omega⟩
  cases z <;> simp [useCount,zl] at m ⊢ <;> omega

theorem pivotC : P.Supported q t h j ⟨single 2,h⟩ := by
  have ch : P.allowed q t h j none := by
    rw [allowed,P.score_out E.outside E.premium,E.tie]
  exact E.book.standard_ok ch

theorem pivotB {z : ℕ} (pos : 0 < z) :
    1 ≤ P.mixedBid q t h z j := by
  have e := E.choice j
  rw [E.ordinary] at e
  rw [mixedBid,lower_eq e,P.outside E.outside]
  have n := mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ z by exact_mod_cast pos))
    (P.rho_pos j).le
  linarith

end Event
end EFX.Board
