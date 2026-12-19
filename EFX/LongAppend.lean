import EFX.LongData

/-! Safe additions to bundles containing C. -/
noncomputable section
namespace EFX.Board.Selection.Flow
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {k n e z p x y w q : ℕ} {u v b : ι} {X Y : Allocation ι}


variable {D : Layout ι} {L : ℝ}

def Proper (P : Board ι) (D : Layout ι) :=
  ∀ k, ∀ v ∈ P.G, D.base k v = cb k ∨ 0 < D.base k v 1

theorem Time.level (H : Rules P D) (T : Time P D k n) : k ≤ D.initial + n := by
  have e := Nat.le_mul_of_pos_right (k-D.initial) (Finset.card_pos.mpr H.inner)
  have := T.spent
  omega

theorem Time.next (H : Rules P D) (T : Time P D k n) (lt : n < D.fuel) :
    k+1 ≤ D.limit := by have := T.level H; have := H.cap; omega

omit [DecidableEq ι] in
theorem pair_bill (P : Board ι) (u : ι) (x y : ℕ) :
    BidFirst.bill P u (Excess.pair x y) = (x : ℝ) + y * P.rho u + P.K u := by
  simp [BidFirst.bill,Excess.pair,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd]

theorem pair_step (x y : ℕ) : Excess.pair x y + single 1 = Excess.pair x (y+1) := by
  unfold Excess.pair triple
  rw [parcel_succ y 1]
  ac_rfl

omit [DecidableEq ι] in
theorem cb_append (paid : P.K u + (k : ℝ)*P.rho u ≤ L)
    (bulk : ((k : ℝ)+1)*P.rho u ≤ L) : Safe P u L (cb k + single 1) := by
  rw [cb_step,Safe,cb_bill,Nat.cast_succ]
  refine ⟨by linarith only [paid,P.rho_le u],?_⟩
  intro p hp
  rcases BidFirst.labels.cover p with rfl|rfl|rfl
  · simp [cb,BidFirst.labels.fst] at hp
  · simp [row]; linarith only [paid]
  simp [row]; linarith only [bulk]

omit [DecidableEq ι] in
theorem f_append (f : u ∉ P.G) (floor : (q : ℝ) ≤ L) (small : x+y < q)
    (old : BidFirst.bill P u (Excess.pair x y) ≤ L) :
    Safe P u L (Excess.pair x y + single 1) := by
  rw [pair_step,Safe,pair_bill,Nat.cast_succ]
  rw [pair_bill] at old
  have e : (x : ℝ)+y+1 ≤ q := by exact_mod_cast small
  have h := mul_le_mul_of_nonneg_left (rhoF f)
    (show 0 ≤ (y : ℝ)+1 from add_nonneg (Nat.cast_nonneg _) zero_le_one)
  refine ⟨by linarith only [old,P.rho_le u],?_⟩
  intro p _
  rcases BidFirst.labels.cover p with rfl|rfl|rfl
  · simp [row]; linarith only [old,rhoF f]
  · simp [row]; linarith only [old]
  simp [row]; linarith only [h,e,floor]

omit [DecidableEq ι] in
theorem g_append (g : u ∈ P.G) (floor : (q : ℝ)*P.rho u ≤ L) (small : x+y < k)
    (le : k ≤ q) (paid : P.K u + (k : ℝ)*P.rho u ≤ L) :
    Safe P u L (Excess.pair x y + single 1) := by
  rw [pair_step,Safe,pair_bill,Nat.cast_succ]
  have e : (x : ℝ)+y+1 ≤ k := by exact_mod_cast small
  have h := mul_le_mul_of_nonneg_left (rhoG g) (Nat.cast_nonneg x (α := ℝ))
  have full := mul_le_mul_of_nonneg_right e (P.rho_pos u).le
  have hq := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ q by exact_mod_cast le) (P.rho_pos u).le
  refine ⟨by linarith only [h,full,paid,P.one_R u],?_⟩
  intro p _
  rcases BidFirst.labels.cover p with rfl|rfl|rfl
  · simp [row]; linarith only [h,full,paid]
  · simp [row]; linarith only [h,full,paid,rhoG g]
  simp [row]; linarith only [h,full,hq,floor]

omit [DecidableEq ι] in
theorem pair_less (f : u ∉ P.G) (old : BidFirst.bill P u (Excess.pair x y) ≤ L)
    (lt : L < P.K u + (k : ℝ)*P.rho u) : x+y < k := by
  by_contra! h
  have e : (k : ℝ) ≤ (x : ℝ)+y := by exact_mod_cast h
  rw [pair_bill] at old
  linarith only [old,lt,mul_le_mul_of_nonneg_left (rhoF f) (Nat.cast_nonneg x (α:=ℝ)),
    mul_le_mul_of_nonneg_right e (P.rho_pos u).le]

omit [DecidableEq ι] in
theorem common (A : Bundle) (has : 0 < A 1) (old : Safe P u L A) :
    Safe P u (L + P.rho u) (A + single 1) := by
  rw [Safe,plus_b]
  refine ⟨by linarith only [old.1],?_⟩
  intro p hp
  have pos : 0 < A p := by
    by_cases e : p = 1
    · rwa [e]
    simpa [single,Ne.symm e] using hp
  linarith only [old.2 p pos]

end EFX.Board.Selection.Flow

