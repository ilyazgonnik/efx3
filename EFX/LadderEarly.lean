import EFX.LadderMix

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


include L
variable {m k : ℕ}

theorem extras_mono {w x : ℝ} (le : w ≤ x) : L.extras w ≤ L.extras x :=
  Finset.sum_le_sum fun _ _ =>
    Nat.ceil_le.mpr ((sub_le_sub le le_rfl).trans (Nat.le_ceil _))

theorem launch (pos : 0 < L.omega) (sm : L.startM ≤ m)
    (high : (m : ℝ)+L.omega ≤ h) (cap : k+2 ≤ L.fset.card)
    (lo : L.base m + k + L.extras m ≤ P.s 0)
    (hi : P.s 0 ≤ L.base m + k + L.extras (m+L.omega)) : Solvable P.v P.s := by
  obtain ⟨b,y,U⟩ := L.bidder pos sm
  obtain ⟨n,J,B,W⟩ := L.rounds b U.room cap
  obtain ⟨Z,sum,T⟩ := ticks L.gset L.charge d (m : ℝ) (m+L.omega) (by linarith)
    (P.s 0 - (L.base m + k))
    (show L.extras m ≤ _ by omega) (show _ ≤ L.extras (m+L.omega) by omega)
  apply Layer.solve (L := L) (A := L.stack b J m) (B := B) (b := b) (Z := Z)
  refine ⟨U.out,?_,W.sum,fun v g z => (T.cap v g z).trans_le high,T.paid,
    fun u f => (U.guard W pos sm f).1,?_,fun u f v g => U.inside W pos sm f g,?_,?_⟩
  · rw [W.sumA m ((Nat.le_succ _).trans (L.atStart pos sm).1),sum]
    change L.base m + k + _ = _
    exact Nat.add_sub_of_le (by omega)
  · intro u f v g z
    exact (L.early pos (L.pool_out U.out f) g (T.cap v g z)).1.trans
      (U.guard W pos sm f).2
  · intro u g v f
    exact (U.observer W pos sm (Finset.mem_sdiff.mp g).1 f).trans
      (add_le_add (T.low u g) le_rfl)
  · intro u _ v f
    by_cases g : u ∈ P.G
    · exact (U.observer W pos sm g f).trans (add_le_add (by linarith only [pos,high]) le_rfl)
    exact (U.exterior W pos sm g f).trans (add_le_add high le_rfl)

theorem base_next (pos : 0 < L.omega) (sm : L.startM ≤ m) :
    L.base (m+1) = L.base m + L.fset.card := by
  have z := (L.atStart pos sm).2
  unfold base
  rw [Nat.mul_succ]
  omega

/-- One entire ordinary layer. At the last layer c may cut the G
increments short, but the reserve has already been paid. -/
theorem fill (pos : 0 < L.omega) (many : 2 ≤ L.fset.card) (sm : L.startM ≤ m)
    {c : ℝ} (high : (m : ℝ)+L.omega ≤ c) (stop : c ≤ h) (stop' : c ≤ m+1)
    (lo : L.stage m ≤ P.s 0)
    (hi : P.s 0 ≤ L.base (m+1)-1 + L.extras c) : Solvable P.v P.s := by
  by_cases big : L.base (m+1) - 1 + L.extras (m+L.omega) ≤ P.s 0
  · apply L.lag pos (sm.trans (Nat.le_succ _)) _ stop _ _ hi
    · push_cast; linarith only [high]
    · push_cast; linarith only [pos,stop']
    · simpa using big
  let k := min (L.fset.card-2) (P.s 0-L.stage m)
  have eq := L.base_next pos sm
  have le : L.extras m ≤ L.extras (m+L.omega) :=
    L.extras_mono (by linarith only [pos])
  apply L.launch pos sm (high.trans stop) (k := k)
  · unfold k; omega
  · dsimp [k,stage] at *; omega
  · dsimp [k,stage] at *; omega

end Ladder
end EFX.Board
