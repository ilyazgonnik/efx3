import EFX.LadderSlots
import EFX.LadderFill

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


def pack (L : P.Ladder q t h X i j r a p d) (b : ι) (A B Z : ι → ℕ) : Allocation ι :=
  fun u => if u ∈ L.pool b then mix (A u) (B u)
    else if u ∈ L.gset then mix (Z u) (L.countB u) else single 2

structure Layer (L : P.Ladder q t h X i j r a p d) (b : ι) (A B Z : ι → ℕ) : Prop where
  out : b ∉ P.G
  sumA : (∑ u ∈ L.pool b, A u) + (∑ u ∈ L.gset, Z u) = P.s 0
  sumB : (∑ u ∈ L.pool b, B u) = r
  gcap : ∀ v ∈ L.gset, 0 < Z v → L.charge v + Z v - 1 < h
  gg : ∀ v ∈ L.gset, 0 < Z v → ∀ u ∈ L.gset,
    L.charge v + Z v - 1 ≤ L.charge u + Z u
  fbare : ∀ u ∈ L.pool b, (q : ℝ)*P.rho u ≤ score P u (A u) (B u)
  fg : ∀ u ∈ L.pool b, ∀ v ∈ L.gset, 0 < Z v →
    loss P u (Z v) (L.countB v) ≤ score P u (A u) (B u)
  ff : ∀ u ∈ L.pool b, ∀ v ∈ L.pool b,
    loss P u (A v) (B v) ≤ score P u (A u) (B u)
  gf : ∀ u ∈ L.gset, ∀ v ∈ L.pool b,
    loss P u (A v) (B v) ≤ L.charge u + Z u + L.net u
  cf : ∀ u ∉ L.active b, ∀ v ∈ L.pool b,
    loss P u (A v) (B v) ≤ h + L.net u

variable {b u v : ι} {A B Z : ι → ℕ}

theorem packF (h : u ∈ L.pool b) :
    L.pack b A B Z u = mix (A u) (B u) := if_pos h
theorem packG (out : b ∉ P.G) (h : u ∈ L.gset) :
    L.pack b A B Z u = mix (Z u) (L.countB u) := by
  rw [pack,if_neg (fun f => Finset.disjoint_left.mp (L.apart out) f h),if_pos h]
theorem packC (h : u ∉ L.active b) : L.pack b A B Z u = single 2 := by
  simp [active] at h
  simp [pack,h.1,h.2]

theorem split_sum (out : b ∉ P.G) (f : ι → ℕ) :
    (∑ u, f u) = (∑ u ∈ L.pool b, f u) + (∑ u ∈ L.gset, f u) +
        (∑ u ∈ (L.active b)ᶜ, f u) := by
  rw [← Finset.sum_union (L.apart out)]
  exact (Finset.sum_add_sum_compl (L.active b) f).symm

namespace Layer
variable {L} (D : L.Layer b A B Z)
include D

theorem complete : Complete P.s (L.pack b A B Z) := by
  unfold Complete supply
  funext e
  rw [L.split_sum D.out]
  have f : (∑ u ∈ L.pool b, L.pack b A B Z u e) =
      ∑ u ∈ L.pool b, mix (A u) (B u) e := by
    exact Finset.sum_congr rfl fun u g => by rw [L.packF g]
  have g : (∑ u ∈ L.gset, L.pack b A B Z u e) =
      ∑ u ∈ L.gset, mix (Z u) (L.countB u) e := by
    exact Finset.sum_congr rfl fun u v => by rw [L.packG D.out v]
  have c : (∑ u ∈ (L.active b)ᶜ, L.pack b A B Z u e) =
      (L.active b)ᶜ.card * single 2 e := by
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun u v => by rw [L.packC (Finset.mem_compl.mp v)]
  rw [f,g,c,L.title_count D.out]
  rcases L.toEvent.book.hit.n.cover e with rfl|rfl|rfl
  · simpa [mix,parcel,single] using D.sumA
  · simpa [mix,parcel,single,D.sumB,add_comm] using L.countB_sum
  · simp [mix,parcel,single]

theorem g_value (m : u ∈ L.gset) :
    value (P.v u) (L.pack b A B Z u) =
      (L.charge u + Z u + L.net u)*P.v u 0 := by
  rw [L.packG D.out m,mix_value,score,L.gnorm m]; ring

theorem floor (u : ι) :
    ((q : ℝ) * P.rho u) * P.v u 0 ≤ value (P.v u) (L.pack b A B Z u) := by
  by_cases f : u ∈ L.pool b
  · rw [L.packF f,mix_value]
    exact mul_le_mul_of_nonneg_right (D.fbare u f) (P.pos u 0).le
  by_cases g : u ∈ L.gset
  · rw [D.g_value g]
    apply mul_le_mul_of_nonneg_right _ (P.pos u 0).le
    linarith only [L.paid u,L.g_lower u,Nat.cast_nonneg (Z u) (α := ℝ)]
  have c : u ∉ L.active b := by simp [active,f,g]
  rw [L.packC c,value_single,← P.Kc u,L.inactive c]
  apply mul_le_mul_of_nonneg_right _ (P.pos u 0).le
  linarith only [L.paid u,L.qh]

theorem fair : Fair P.v (L.pack b A B Z) := by
  intro u v k hk
  by_cases f : v ∈ L.pool b
  · rw [L.packF f] at hk ⊢
    apply le_trans (mix_erase P u _ _ k hk)
    by_cases fu : u ∈ L.pool b
    · rw [L.packF fu,mix_value]
      exact mul_le_mul_of_nonneg_right (D.ff u fu v f) (P.pos u 0).le
    by_cases gu : u ∈ L.gset
    · rw [D.g_value gu]
      exact mul_le_mul_of_nonneg_right (D.gf u gu v f) (P.pos u 0).le
    have c : u ∉ L.active b := by simp [active,fu,gu]
    rw [L.packC c,value_single,← P.Kc u,L.inactive c]
    exact mul_le_mul_of_nonneg_right (D.cf u c v f) (P.pos u 0).le
  by_cases g : v ∈ L.gset
  · rw [L.packG D.out g] at hk ⊢
    by_cases pos : 0 < Z v
    · apply le_trans (mix_erase P u _ _ k hk)
      by_cases fu : u ∈ L.pool b
      · rw [L.packF fu,mix_value]
        exact mul_le_mul_of_nonneg_right (D.fg u fu v g pos) (P.pos u 0).le
      by_cases gu : u ∈ L.gset
      · rw [D.g_value gu]
        exact mul_le_mul_of_nonneg_right ((L.g_normal g u _).trans
          (add_le_add (D.gg v g pos u gu) le_rfl)) (P.pos u 0).le
      have c : u ∉ L.active b := by simp [active,fu,gu]
      rw [L.packC c,value_single,← P.Kc u,L.inactive c]
      exact mul_le_mul_of_nonneg_right ((L.g_normal g u _).trans
        (add_le_add (D.gcap v g pos).le le_rfl)) (P.pos u 0).le
    have z : Z v = 0 := Nat.eq_zero_of_not_pos pos
    rw [mix,z,parcel_zero,zero_add] at hk ⊢
    have eq : k = 1 := by by_contra ne; simp [parcel,Ne.symm ne] at hk
    apply le_trans _ (D.floor u)
    rw [mul_assoc,P.rho_mul]
    have e := value_erase (P.v u) _ _ hk
    rw [value_parcel,eq] at e
    rw [eq]
    have b := mul_le_mul_of_nonneg_right
      (show (L.countB v : ℝ) ≤ q+1 by exact_mod_cast (L.g_count g).2) (P.pos u 1).le
    linarith only [e,b]
  have c : v ∉ L.active b := by simp [active,f,g]
  rw [L.packC c] at hk ⊢
  have eq : k = 2 := by by_contra ne; simp [single,Ne.symm ne] at hk
  rw [eq,show erase (single 2) 2 = 0 by funext a; simp [erase],value_zero]
  exact value_nonneg (positive_nonnegative P.pos u) _

theorem solve : Solvable P.v P.s := ⟨_,D.complete,D.fair⟩

end Layer
end Ladder
end EFX.Board
