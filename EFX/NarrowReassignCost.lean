import EFX.NarrowBare

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z c y : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v o : ι}
variable {L : P.Ladder q t h X i j r a p d}
variable {Z : Finset ι} {k : ι → ℕ} {π : Equiv.Perm ι}

namespace Bare

omit [DecidableEq ι] in
private theorem safe_paid {Y : Bundle} {x : ℝ} (le : BidFirst.bill P u Y ≤ x) :
    Safe P u x Y := by
  refine ⟨le.trans (le_add_of_nonneg_right (zero_le_one.trans (P.one_R u))),?_⟩
  intro g _
  apply le.trans (le_add_of_nonneg_right _)
  apply le_of_mul_le_mul_right _ (P.pos u 0)
  rw [zero_mul,row_scale]
  exact (P.pos u g).le

/-- When the original bidder holds an ordinary slot, some original ordinary
bidder must hold D or C. No original upper bidder can occupy either slot. -/
theorem displaced (D : Bare L n R Z b z)
    (busy : π b ∈ plain P Z b) (old : π o = b) (free : o ∉ P.G)
    (group : ∀ u ∈ P.G, u ∈ Z ↔ π u ∈ Z) :
    ∃ v ∈ plain P Z b, v = o ∨ π v ∈ Z := by
  by_contra! fail
  let U := plain P Z b ∪ upper P Z
  have sub : U.image π ⊆ U := by
    intro l m
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp m
    have h : u ≠ o ∧ π u ∉ Z := by
      rcases Finset.mem_union.mp hu with g|g
      · exact fail u g
      obtain ⟨ug,uz⟩ := Finset.mem_sdiff.mp g
      exact ⟨fun e => free (e ▸ ug),fun c => uz ((group u ug).mpr c)⟩
    rcases split (P := P) (Z := Z) (b := b) (π u) with dz|g|g|e
    · exact (h.2 dz).elim
    · exact Finset.mem_union_right _ g
    · exact Finset.mem_union_left _ g
    exact (h.1 (π.injective (e.trans old.symm))).elim
  have eq : U.image π = U := Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_of_injective U π.injective).ge
  have mem : π b ∈ U.image π := eq.symm ▸ (show π b ∈ U from Finset.mem_union_left _ busy)
  obtain ⟨l,lm,e⟩ := Finset.mem_image.mp mem
  have bad : b ∈ U := π.injective e ▸ lm
  simp [U,plain,upper,D.outside] at bad

private theorem higher {s u v x : ℝ} (a : 0 < s) (b : 0 < u) (c : u ≤ v) (d : s ≤ x*u) :
    s ≤ x*v := by
  have p : 0 ≤ x := by
    by_contra! f
    exact (mul_neg_of_neg_of_pos f b).not_ge (a.le.trans d)
  exact d.trans (mul_le_mul_of_nonneg_left c p)

theorem return_cost (D : Bare L n R Z b z)
    (S : State P (row0 P q Z b n z) (active P Z) (wallet P q) k π)
    (sameC : ∀ u ∈ Z, k u = c) (sameP : ∀ u ∈ plain P Z b, k u = y)
    (enough : c ≤ k b) (busy : π b ∈ plain P Z b) (old : π o = b)
    (ord : v ∈ plain P Z b) (moved : v = o ∨ π v ∈ Z) (pos : 0 < y) :
    (q : ℝ)+1+(y : ℝ)*P.rho b ≤
      BidFirst.bill P b (line (row0 P q Z b n z) k b) + P.rho b := by
  have live : 0 < line (row0 P q Z b n z) k (π b) 1 := by
    simp [line,p_slot busy,ab,BidFirst.labels.snd,parcel,sameP _ busy,pos]
  have low := (S.fair v (π b)).2 1 live
  rw [p_price busy, sameP _ busy, show BidFirst.row P v 1 = P.rho v by simp [BidFirst.row]] at low
  rw [D.b_price]
  rcases moved with e|e
  · rw [show π v = b from (congrArg π e).trans old,D.b_price] at low
    have est := higher (x := (z : ℝ)+k b-y+1) (show (0 : ℝ) < n by exact_mod_cast D.positive)
      (P.rho_pos v) (D.top v ord) (by linarith only [low])
    linarith only [est]
  rw [c_price e,sameC _ e] at low
  have est := higher (x := (c : ℝ)-y+1)
    (show (0 : ℝ) < (q : ℝ)+1-h by linarith only [D.narrow,L.disc])
    (P.rho_pos v) (D.top v ord) (by linarith only [low,(D.low_plain ord).2])
  linarith only [D.holder,L.net_nn b,est,mul_le_mul_of_nonneg_right
    (show (c : ℝ) ≤ k b by exact_mod_cast enough) (P.rho_pos b).le]

theorem return_guard (D : Bare L n R Z b z)
    (sameC : ∀ u ∈ Z, k u = c) (sameP : ∀ u ∈ plain P Z b, k u = y)
    (enough : c ≤ k b)
    (small : ∀ u ∈ upper P Z, q+1+k u ≤ q+1-n+(z+k b))
    (cost : 0 < y → (q : ℝ)+1+(y : ℝ)*P.rho b ≤
      BidFirst.bill P b (line (row0 P q Z b n z) k b) + P.rho b) :
    let B := BidFirst.bill P b (line (row0 P q Z b n z) k b)
    wallet P q b ≤ B ∧ P.K b + (c : ℝ)*P.rho b ≤ B ∧
    ∀ l, Safe P b B (line (row0 P q Z b n z) k l) := by
  intro B
  have val : B = ((q : ℝ)+1-n)+((z : ℝ)+k b)*P.rho b := D.b_price b
  have le : (q : ℝ) ≤ B := by
    linarith only [val,D.lower,D.holder,L.net_nn b,mul_nonneg (Nat.cast_nonneg (k b)) (P.rho_pos b).le]
  have col : P.K b + (c : ℝ)*P.rho b ≤ B := by
    linarith only [val,D.holderC,mul_le_mul_of_nonneg_right
      (show (c : ℝ) ≤ k b by exact_mod_cast enough) (P.rho_pos b).le]
  refine ⟨(mul_le_of_le_one_right (Nat.cast_nonneg q) (rhoF D.outside)).trans le,col,?_⟩
  intro l
  rcases split (P := P) (Z := Z) (b := b) l with e|e|e|e
  · apply safe_paid
    rw [c_price e,sameC _ e]
    exact col
  · apply safe_paid
    rw [u_price e]
    have sz : (q : ℝ)+1+k l ≤ (q : ℝ)+1-n+(z+k b) := by
      have h : q+1+k l+n ≤ q+1+(z+k b) := by
        have := small l e
        have := D.rank
        omega
      linarith only [show (q : ℝ)+1+k l+n ≤ (q : ℝ)+1+(z+k b) by exact_mod_cast h]
    have pos : (0 : ℝ) ≤ (q : ℝ)+1-n := sub_nonneg.mpr (by exact_mod_cast D.rank.le)
    linarith only [val,mul_le_mul_of_nonneg_right sz (P.rho_pos b).le,
      mul_le_of_le_one_right pos (rhoF D.outside)]
  · have eq : line (row0 P q Z b n z) k l = ab (q+1) y := by
      rw [line,p_slot e,sameP _ e]
      simp [ab,triple]
    rw [eq]
    by_cases pos : 0 < y
    · have ok : (q : ℝ)+1+(y : ℝ)*P.rho b ≤ B + P.rho b := cost pos
      apply ab_safe
      · intro _
        rw [Nat.cast_add,Nat.cast_one]
        linarith only [ok,rhoF D.outside]
      simpa only [Nat.cast_add,Nat.cast_one] using ok
    rw [Nat.eq_zero_of_not_pos pos]
    exact a_safe (by rw [Nat.cast_add,Nat.cast_one]; linarith only [le])
  · subst l; exact safe_paid le_rfl

end Bare
end EFX.Board.Narrow
