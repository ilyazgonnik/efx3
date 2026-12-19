import EFX.FundedReadyEnd
import EFX.BidFirstMain

/-! The F part of the last-layer start. -/
noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y z s p k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {D : Layout ι} {T U V Z : Finset ι} {Y W : Allocation ι}

variable {L : Frame P q t h X i j r a l w b m}
namespace Launch
variable (H : Launch L d z s U)
include H


def seed (H : Launch L d z s U) (Z V : Finset ι) (u : ι) :=
  if u ∈ P.G then H.D.base 0 u
  else if u ∈ Z then cb 0
  else if u = d then ab (⌊h⌋₊-b) z
  else if u ∈ V then ab ⌊h⌋₊ 1
  else ab (⌊h⌋₊+1) 0

theorem admissible (f : u ∉ P.G) (Z V : Finset ι) :
    active h b z 0 (H.seed Z V u) ∨ H.seed Z V u = cb 0 := by
  rw [seed,if_neg f]
  split
  · exact Or.inr rfl
  left
  split
  · exact Or.inl ⟨z,le_rfl,le_rfl,rfl⟩
  split
  · exact Or.inr (Or.inl ⟨1,le_rfl,le_rfl,rfl⟩)
  exact Or.inr (Or.inr ⟨0,le_rfl,rfl⟩)

theorem own (R : Roster P q t h X a d Z) (V : Finset ι) (f : u ∉ P.G) :
    protectF P q t h d u ≤ BidFirst.bill P u (H.seed Z V u) := by
  rw [seed,if_neg f,protectF,base]
  have m := Nat.cast_nonneg ⌊h⌋₊ (α:=ℝ)
  have nn := P.surplus_nn q t h u
  by_cases c : u ∈ Z
  · have eq := R.entitled u c
    rw [netF _ _ _ _ _ f] at eq
    have p : h ≤ P.K u := by linarith
    rw [if_pos c,if_pos (Or.inr p),cb_bill,Nat.cast_zero,zero_mul,zero_add]
    apply max_le <;> linarith only [eq,L.floor,m,nn]
  rw [if_neg c]
  by_cases e : u = d
  · subst u
    rw [if_pos rfl,if_pos (Or.inl rfl),ab_bill,Nat.cast_sub L.room]
    have win := H.sel.meets
    rw [netF _ _ _ _ _ f] at win
    apply max_le <;> linarith only [win,nn,m]
  rw [if_neg e]
  have z := R.free u f c e
  rw [netF _ _ _ _ _ f] at z
  rw [z,add_zero]
  have p := rhoF f
  have r := P.rho_pos u
  split_ifs <;> rw [ab_bill] <;> push_cast <;> apply max_le <;> linarith only [m,p,r]

theorem tiny_ok (p : ℕ) (A : Bundle) (slot : active h b z p A) :
    A 2 = 0 ∧ tiny P q t h d A := by
  rcases slot with ⟨y,lo,_,rfl⟩|⟨y,lo,_,rfl⟩|⟨y,_,rfl⟩
  · refine ⟨by simp [ab,BidFirst.labels.thd],?_⟩
    intro test v f
    have eq : y = z := by
      by_contra ne
      have inc : (z : ℝ)+1 ≤ y := by exact_mod_cast (show z+1 ≤ y by omega)
      rcases test with n|n
      · rw [ab,BidFirst.labels.snd] at n
        omega
      rw [ab_bill,Nat.cast_sub L.room] at n
      linarith only [n,mul_le_mul_of_nonneg_right inc (P.rho_pos d).le,H.sel.meets,L.net_nn d]
    subst y
    have e := H.sel.safe (⌊h⌋₊-b) v
    rw [Nat.cast_sub L.room,sub_add_cancel,netF _ _ _ _ _ f] at e
    exact e
  · refine ⟨by simp [ab,BidFirst.labels.thd],?_⟩
    intro test
    rcases test with n|n
    · rw [ab,BidFirst.labels.snd] at n; omega
    rw [ab_bill] at n
    exact (n.not_ge (add_le_add_left (le_mul_of_one_le_left (P.rho_pos _).le (by exact_mod_cast lo)) _)).elim
  refine ⟨by simp [ab,BidFirst.labels.thd],?_⟩
  intro test v f
  have z : y = 0 := by
    rcases test with n|n
    · simpa [ab,BidFirst.labels.snd] using n
    rw [ab_bill,Nat.cast_succ] at n
    linarith only [n,rhoF H.sel.donor,mul_nonneg (Nat.cast_nonneg y (α:=ℝ)) (P.rho_pos d).le]
  subst y
  apply a_safe
  rw [base,Nat.cast_succ]
  linarith only [P.surplus_nn q t h v]

theorem f_safe (A : Bundle) (slot : active h b z 0 A ∨ A = cb 0) (f : u ∉ P.G) :
    Safe P u (base P q t h u) A := by
  have nn := P.surplus_nn q t h u
  have h0 := Nat.cast_nonneg ⌊h⌋₊ (α:=ℝ)
  rcases slot with (⟨y,lo,hi,rfl⟩|⟨y,lo,hi,rfl⟩|⟨y,hi,rfl⟩)|rfl
  · have eq : y = z := by omega
    subst y
    have e := H.sel.safe (⌊h⌋₊-b) u
    rw [Nat.cast_sub L.room,sub_add_cancel,netF _ _ _ _ _ f] at e
    exact e
  · have eq : y = 1 := by omega
    subst y
    apply ab_safe
    · intro _; unfold base; push_cast; linarith only [nn,rhoF f]
    unfold base; push_cast; linarith only [nn]
  · have eq : y = 0 := by omega
    subst y
    apply a_safe
    rw [base,Nat.cast_succ]
    linarith only [nn]
  rw [Safe,cb_bill,Nat.cast_zero,zero_mul,zero_add,base]
  refine ⟨by linarith only [P.surplusC q t h u,Nat.lt_floor_add_one h,P.one_R u],?_⟩
  intro j pos
  rcases BidFirst.labels.cover j with rfl|rfl|rfl
  · simp [cb,BidFirst.labels.fst] at pos
  · simp [cb,BidFirst.labels.snd] at pos
  simp [row]
  linarith

theorem seed_safe (R : Roster P q t h X a d Z) (V : Finset ι) (u v : ι) :
    Safe P u (BidFirst.bill P u (H.seed Z V u)) (H.seed Z V v) := by
  by_cases g : v ∈ P.G
  · rw [show H.seed Z V v = H.D.base 0 v by simp [seed,g]]
    apply (H.launch_G v g u).mono
    by_cases gu : u ∈ P.G
    · simp [gu,seed]
    rw [if_neg gu]
    exact (le_max_left _ _).trans (H.own R V gu)
  by_cases gu : u ∈ P.G
  · rw [show H.seed Z V u = H.D.base 0 u by simp [seed,gu]]
    rcases H.admissible g Z V with p|p
    · exact H.safe_active (Nat.zero_le _) p gu
    rw [p]; exact H.cb_zero gu
  exact (H.f_safe _ (H.admissible g Z V) gu).mono ((le_max_left _ _).trans (H.own R V gu))

end Launch
end EFX.Board.Selection.Last

