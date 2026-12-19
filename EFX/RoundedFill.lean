import EFX.Entry

/-! Padding at minimum current price. The price one increment before
the last is strictly below any current price with earlier priority. -/
noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a p : ℝ} {w l d : ι}

namespace RoundFill
variable {A : Allocation ι} {π : ι → ℝ} {key : ι → ℕ} {x : ι → ℕ}

def Level (π : ι → ℝ) (key : ι → ℕ) (x : ι → ℕ) (c : ℝ) :=
  (∀ j, c ≤ totalPrice π x j) ∧
    ∀ j, 0 < x j → ∀ i, totalPrice π x j - 1 ≤ totalPrice π x i ∧
      (key i < key j → totalPrice π x j - 1 < totalPrice π x i)

theorem fill [Nonempty ι] (A : Allocation ι) (π : ι → ℝ) (key : ι → ℕ) (c : ℝ) (n : ℕ) :
    ∃ x, Level π key x c ∧ supply (padded A 0 x) =
      supply (padded A 0 (due π c)) + parcel n 0 := by
  induction n with
  | zero =>
    refine ⟨due π c,⟨due_pays π c,?_⟩,by simp⟩
    intro j hj i
    have lt : totalPrice π (due π c) j - 1 < totalPrice π (due π c) i := by
      linarith only [due_min hj,due_pays π c i]
    exact ⟨lt.le,fun _ => lt⟩
  | succ n ih =>
    obtain ⟨x,⟨floor,last⟩,sx⟩ := ih
    obtain ⟨k,first⟩ := lex_min (totalPrice π x) key
    let y := fun a => if a = k then x a + 1 else x a
    have step : padded A 0 y = give (padded A 0 x) 0 k := by
      funext a
      by_cases e : a = k <;> simp [padded,give,y,e,parcel_succ,add_assoc]
    have mono (a : ι) : totalPrice π x a ≤ totalPrice π y a := by
      have z : x a ≤ y a := by unfold y; split <;> omega
      exact add_le_add le_rfl (Nat.cast_le.mpr z)
    refine ⟨y,⟨fun a => (floor a).trans (mono a),?_⟩,?_⟩
    · intro j hj i
      by_cases e : j = k
      · subst j
        rw [show totalPrice π y k - 1 = totalPrice π x k by simp [totalPrice,y]; ring]
        exact ⟨(le_of_not_gt (fun h => first i (Or.inl h))).trans (mono i),
          fun h => (lt_of_not_ge (fun z => first i (before_of_le z h))).trans_le (mono i)⟩
      have f : y j = x j := if_neg e
      rw [f] at hj
      rw [show totalPrice π y j = totalPrice π x j by rw [totalPrice,f,totalPrice]]
      exact ⟨(last j hj i).1.trans (mono i),fun h => ((last j hj i).2 h).trans_le (mono i)⟩
    rw [step,supply_give,sx,parcel_succ,add_assoc]

/-- A bid at most ceil(z)-δ is affordable for an observer at any
strictly larger price in ℕ or ℕ-δ. -/
theorem lattice {z b v : ℝ} {k n : ℕ}
    (pos : 0 ≤ z) (price : z + k < v + n) (grid : v = 0 ∨ v = h)
    (bid : b ≤ (⌈z⌉₊ : ℝ) - ((⌈h⌉₊ : ℝ) - h)) :
    b + k ≤ v + n := by
  have vv : v ≤ (⌈v⌉₊ : ℝ) := Nat.le_ceil _
  have nn : k ≤ ⌈v⌉₊ + n := by
    have le : (k : ℝ) ≤ ⌈v⌉₊ + (n : ℝ) := by linarith only [price,vv,pos]
    exact_mod_cast le
  have zz : ⌈z⌉₊ ≤ ⌈v⌉₊ + n - k := by
    rw [Nat.ceil_le,Nat.cast_sub nn,Nat.cast_add]
    linarith only [price,vv]
  have bound : (⌈z⌉₊ : ℝ) + k ≤ ⌈v⌉₊ + (n : ℝ) := by
    exact_mod_cast (Nat.le_sub_iff_add_le nn).mp zz
  rcases grid with rfl|rfl
  · simp only [Nat.ceil_zero,Nat.cast_zero] at bound
    linarith only [bid,bound,Nat.le_ceil h]
  linarith only [bid,bound]

end RoundFill
end EFX.Board
