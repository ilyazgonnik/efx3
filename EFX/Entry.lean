import EFX.UnitCase
import EFX.RepriceSafety
import EFX.BidFirstLadder

/-!
Glue between the price sweep, the unit interval, discounted G moves and
the F bidder ladder. Neither of the construction goals below is assumed
as an axiom. The two directions of the reduction are proved here.
-/
noncomputable section
namespace EFX
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Board
variable {P : Board ι} {Z : Finset ι} {x : ℝ}
variable {q r : ℕ} {t h m a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

theorem Input.distinct (H : P.Input Z x) (b : ι) {g f : Good} (ne : g ≠ f) :
    P.v b g ≠ P.v b f := by
  have fit (k : Good) : single k ≤ P.s := by
    intro u
    by_cases e : k = u
    · rw [single,if_pos e]
      exact H.rem.nonempty u
    simp [single,e]
  intro eq
  have e := H.strict b _ _ (fit g) (fit f) (by simpa using eq)
  have diff := congrFun e f
  simp [single,ne] at diff

structure Interior (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) : Prop extends P.Later q t h X i j r where
  unit : h ≤ (q : ℝ)+1 →
    P.s 0 < (q+1)*(P.Gᶜ \ owners X).card ∧ (q+1)*(P.G \ owners X).card < P.s 1
  costly : P.s 1 < (q+1)*(P.G \ owners X).card →
    P.s 0 < q*(P.Gᶜ \ owners X).card + (owners X)ᶜ.card*⌈h-q⌉₊

theorem Event.interior (E : P.Event q t h X i j r) (no : ¬ Solvable P.v P.s) :
    P.Interior q t h X i j r := by
  refine ⟨E.later no,fun u => ⟨?_,?_⟩,?_⟩
  · exact lt_of_not_ge (fun a => no (E.unit_left u a))
  · exact lt_of_not_ge (fun b => no (E.unit_room u b))
  · exact fun b => lt_of_not_ge (fun a => no (E.priced_room b a))

theorem Ladder.threshold_eq (L : P.Ladder q t h X i j r a p d) :
    L.start = P.threshold q X (a+p) := by
  rw [Ladder.start,Ladder.fset,threshold,Nat.mul_comm _ q,sub_add_eq_sub_sub]

def Ladder.standardCost (L : P.Ladder q t h X i j r a p d) :=
  L.fset.card * ⌈h⌉₊ + L.extras h

theorem Ladder.unsolved_range (L : P.Ladder q t h X i j r a p d)
    (no : ¬ Solvable P.v P.s) (cap : r ≤ P.s 2+1) :
    P.s 0 ≤ L.finalA ∨ L.standardCost ≤ P.s 0 := by
  by_cases lo : P.s 0 ≤ L.finalA
  · exact Or.inl lo
  exact Or.inr (le_of_not_gt (fun h => no (L.first_regular (lt_of_not_ge lo) h cap)))

end Board

def CloseLow (ι : Type) [Fintype ι] [DecidableEq ι] :=
  ∀ (P : Board ι) Z x q t h X i j r m, P.Input Z x → ¬ P.deep Z →
    P.Interior q t h X i j r → P.Peak q t h r m →
    P.s 0 < P.threshold q X m → Solvable P.v P.s

def CloseLadder (ι : Type) [Fintype ι] [DecidableEq ι] :=
  ∀ (P : Board ι) Z x q t h X i j r a p d, P.Input Z x → ¬ P.deep Z →
    P.Interior q t h X i j r → P.Peak q t h r (a+p) →
    ∀ L : P.Ladder q t h X i j r a p d, L.start ≤ P.s 0 →
      (r ≤ P.s 2+1 → P.s 0 ≤ L.finalA ∨ L.standardCost ≤ P.s 0) → Solvable P.v P.s

theorem later_of_entry (low : CloseLow ι) (ladder : CloseLadder ι) : CloseLater ι := by
  intro P Z x q t h X i j r I nd E
  by_contra no
  have U := E.toEvent.interior no
  obtain ⟨m,M⟩ := E.toEvent.peak
  rcases lt_or_ge (P.s 0) (P.threshold q X m) with lt|paid
  · exact no (low P Z x q t h X i j r m I nd U M lt)
  rcases E.toEvent.enter E.many M paid with sol|⟨a,d,L⟩
  · exact no sol
  have eq : a+(m-a) = m := by ring
  exact no (ladder P Z x q t h X i j r a (m-a) d I nd U (by rwa [eq]) L
    (by rwa [L.threshold_eq,eq]) (L.unsolved_range no))

variable [Nonempty ι]

theorem entry_iff : ThreeTypesWithZeros ι ↔ CloseLow ι ∧ CloseLadder ι := by
  constructor
  · intro all
    constructor
    · intro P; intros; exact all _ _ (positive_nonnegative P.pos)
    · intro P; intros; exact all _ _ (positive_nonnegative P.pos)
  · rintro ⟨low,ladder⟩
    exact later_iff.mpr (later_of_entry low ladder)

theorem requested_of_entry (low : CloseLow ι) (ladder : CloseLadder ι) : Requested ι :=
  requested_of_later (later_of_entry low ladder)

end EFX
