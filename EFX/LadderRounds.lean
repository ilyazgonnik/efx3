import EFX.LadderSlots

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


/-- Only the low ordinary positions can receive the remaining B copies.
Complete rounds include the bidder, partial rounds do not. -/
structure Rounds (L : P.Ladder q t h X i j r a p d) (b : ι) (y k n : ℕ)
    (J : Finset ι) (B : ι → ℕ) : Prop where
  sub : J ⊆ L.others b
  card : J.card = k
  donor : B b = y+n
  spare : y+n < r
  high : ∀ u ∈ J, B u = 0
  low : ∀ u ∈ L.others b, u ∉ J → n ≤ B u ∧ B u ≤ n+1
  limit : ∀ u ∈ L.others b, B u + y ≤ r
  sum : (∑ u ∈ L.pool b, B u) = r

variable {k n y : ℕ} {J : Finset ι} {b : ι}
include L

theorem rounds (b : ι) (room : y < r) (cap : k+2 ≤ L.fset.card) :
    ∃ n J B, L.Rounds b y k n J B := by
  have c := L.others_size b
  obtain ⟨J,_,sub,card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (L.others b)) (by simp) (by omega : k ≤ (L.others b).card)
  let V := L.others b \ J
  have v : 0 < V.card := by unfold V; rw [Finset.card_sdiff_of_subset sub]; omega
  let n := (r-y) / (V.card+1)
  let z := (r-y) % (V.card+1)
  have e : (V.card+1)*n + z = r-y := Nat.div_add_mod _ _
  have l : z ≤ V.card := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  obtain ⟨T,_,ts,ct⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset V) (by simp) l
  let B : ι → ℕ := fun u => if u = b then y+n else if u ∈ J then 0 else n + Dense.flag T u
  have d : B b = y+n := by simp [B]
  have h (u : ι) (j : u ∈ J) : B u = 0 := by simp [B,L.other_ne (sub j),j]
  have eq (u : ι) (m : u ∈ V) : B u = n + Dense.flag T u := by
    obtain ⟨o,a⟩ := Finset.mem_sdiff.mp m
    simp [B,L.other_ne o,a]
  rw [Nat.succ_mul] at e
  have spare : y+n < r := by
    have := Nat.le_mul_of_pos_left n v
    omega
  refine ⟨n,J,B,sub,card,d,spare,h,?_,?_,?_⟩
  · intro u o j
    rw [eq u (Finset.mem_sdiff.mpr ⟨o,j⟩)]
    have := Dense.flag_le T u
    omega
  · intro u o
    by_cases m : u ∈ J
    · rw [h u m]; omega
    rw [eq u (Finset.mem_sdiff.mpr ⟨o,m⟩)]
    have := Dense.flag_le T u
    omega
  have vT : (∑ u ∈ V, Dense.flag T u) = z := by
    rw [← ct,← Dense.sum_flag]
    exact Finset.sum_subset (Finset.subset_univ _) (fun _ _ ne => if_neg (fun w => ne (ts w)))
  have vl : (∑ u ∈ V, B u) = V.card*n + z := by
    rw [Finset.sum_congr rfl eq,Finset.sum_add_distrib,
      Finset.sum_const,smul_eq_mul,vT]
  have vz : (∑ u ∈ L.others b, B u) = V.card*n + z := by
    rw [← vl]
    symm
    apply Finset.sum_subset (show V ⊆ L.others b from Finset.sdiff_subset)
    intro u o bad
    exact h u (Classical.byContradiction fun w => bad (Finset.mem_sdiff.mpr ⟨o,w⟩))
  rw [pool,Finset.sum_insert (fun o => L.other_ne o rfl),vz,d]
  omega

def stack (L : P.Ladder q t h X i j r a p d) (b : ι) (J : Finset ι) (m : ℕ) (u : ι) :=
  if u = b then m - L.height else m + Dense.flag J u

namespace Rounds
variable {L} {B : ι → ℕ} (W : L.Rounds b y k n J B)
include W
theorem sumA (m : ℕ) (le : L.height ≤ m) :
    (∑ u ∈ L.pool b, L.stack b J m u) = L.fset.card*m-L.height + k := by
  have oth : (∑ u ∈ L.others b, Dense.flag J u) = k := by
    rw [← W.card,← Dense.sum_flag]
    exact Finset.sum_subset (Finset.subset_univ _) (fun _ _ ne => if_neg (fun w => ne (W.sub w)))
  have sum : (∑ u ∈ L.others b, L.stack b J m u) = (L.fset.card-1)*m + k := by
    have e (u : ι) (h : u ∈ L.others b) : L.stack b J m u = m + Dense.flag J u :=
      if_neg (L.other_ne h)
    rw [Finset.sum_congr rfl e,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
      L.others_size,oth]
  have lower := Nat.le_mul_of_pos_left m L.cardpos
  rw [pool,Finset.sum_insert (fun o => L.other_ne o rfl),sum,Nat.sub_mul,one_mul,
    show L.stack b J m b = m-L.height from if_pos rfl]
  omega
end Rounds

end Ladder
end EFX.Board
