import EFX.NarrowPick

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

variable {A : Allocation ι} {k : ι → ℕ} {π : Equiv.Perm ι} {F : Finset ι}
variable {w : ι → ℝ} {T : ℕ}

def line (A : Allocation ι) (k : ι → ℕ) (u : ι) : Bundle := A u + parcel (k u) 1

omit [DecidableEq ι] in
theorem value_line (P : Board ι) (A : Allocation ι) (k : ι → ℕ) (u l : ι) :
    BidFirst.bill P u (line A k l) = BidFirst.bill P u (A l) + (k l : ℝ)*P.rho u := by
  simp [line,BidFirst.bill,parcel]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem line_zero (A : Allocation ι) (l : ι) : line A (fun _ => 0) l = A l := by
  funext p
  simp [line]

structure Frame (P : Board ι) (A : Allocation ι) (F : Finset ι) (w : ι → ℝ) (T : ℕ) :
    Prop where
  live : F.Nonempty
  pos : ∀ u, 0 < w u
  guard : ∀ u, (T : ℝ)*P.rho u ≤ w u
  first : supply A 0 = P.s 0
  second : supply A 1 + T = P.s 1
  third : supply A 2 = P.s 2
  titles : ∀ l, 0 < A l 2 → A l = cb 0

structure State (P : Board ι) (A : Allocation ι) (F : Finset ι) (w : ι → ℝ)
    (k : ι → ℕ) (π : Equiv.Perm ι) : Prop where
  floor : ∀ u, w u ≤ BidFirst.bill P u (line A k (π u))
  fair : ∀ u l, Safe P u (BidFirst.bill P u (line A k (π u))) (line A k l)
  noA : ∀ u ∈ P.G, A (π u) 0 = 0
  fix : ∀ u ∉ F, π u = u

def Next (P : Board ι) (A : Allocation ι) (F : Finset ι) (w : ι → ℝ) (k : ι → ℕ) :=
  ∃ (k' : ι → ℕ) (π' : Equiv.Perm ι),
    (∑ l, k' l) = (∑ l, k l) + 1 ∧ State P A F w k' π'

def owns (P : Board ι) (A : Allocation ι) (k : ι → ℕ) (π : Equiv.Perm ι) (u : ι) :=
  BidFirst.bill P u (line A k (π u))

def Normal (P : Board ι) (A : Allocation ι) (F : Finset ι)
    (k : ι → ℕ) (π : Equiv.Perm ι) :=
  (∀ i ∈ F, ∀ j ∈ F, i ∉ P.G → j ∉ P.G →
    owns P A k π i < BidFirst.bill P i (line A k (π j)) →
      BidFirst.bill P j (line A k (π i)) ≤ owns P A k π j) ∧
  ∃ b ∈ F, ∀ u ∈ F, (u ∈ P.G → A (π b) 0 = 0) →
    BidFirst.bill P u (line A k (π b)) ≤ owns P A k π u

namespace State
variable (S : State P A F w k π)
include S

theorem settle (D : Frame P A F w T) :
    ∃ σ : Equiv.Perm ι, State P A F w k σ ∧ Normal P A F k σ := by
  let v := fun u l => if u ∈ P.G → A (π l) 0 = 0 then BidFirst.bill P u (line A k (π l)) else 0
  have own (u : ι) : v u u = BidFirst.bill P u (line A k (π u)) := if_pos (S.noA u)
  obtain ⟨σ,fixed,up,two,b,bm,src⟩ := pick F D.live v
  let τ := σ.trans π
  have keep (u : ι) : u ∈ P.G → A (π (σ u)) 0 = 0 := by
    intro ug
    by_contra! ne
    have c := up u
    rw [own u,show v u (σ u) = 0 from if_neg (fun e => ne (e ug))] at c
    exact (D.pos u).not_ge ((S.floor u).trans c)
  have curr (u : ι) : v u (σ u) = BidFirst.bill P u (line A k (τ u)) := if_pos (keep u)
  have grow (u : ι) : BidFirst.bill P u (line A k (π u)) ≤ BidFirst.bill P u (line A k (τ u)) := by
    rw [← own,← curr]; exact up u
  refine ⟨τ,⟨fun u => (S.floor u).trans (grow u),
    fun u l => (S.fair u l).mono (grow u),keep,?_⟩,?_,b,bm,?_⟩
  · intro u e
    change π (σ u) = u
    rw [fixed u e,S.fix u e]
  · intro i ni j nj fi fj y
    have h : v i (σ i) < v i (σ j) := by
      rw [curr,show v i (σ j) = BidFirst.bill P i (line A k (τ j)) from if_pos (fun e => (fi e).elim)]
      exact y
    have r := two i ni j nj h
    rw [curr,show v j (σ i) = BidFirst.bill P j (line A k (τ i)) from if_pos (fun e => (fj e).elim)] at r
    exact r
  intro u m e
  have l := src u m
  rw [curr,show v u (σ b) = BidFirst.bill P u (line A k (τ b)) from if_pos e] at l
  exact l

theorem append (l : ι) (check : ∀ u, Safe P u (owns P A k π u) (line A k l + single 1)) :
    Next P A F w k := by
  let f := fun j => k j + if j = l then 1 else 0
  have plus : line A f l = line A k l + single 1 := by
    simp [f,line,parcel_succ,add_assoc]
  have stable (j : ι) (ne : j ≠ l) : line A f j = line A k j := by simp [f,line,ne]
  have up (u : ι) : owns P A k π u ≤ owns P A f π u := by
    unfold owns
    by_cases e : π u = l
    · rw [e,plus,plus_b]
      exact le_add_of_nonneg_right (P.rho_pos u).le
    rw [stable _ e]
  refine ⟨f,π,by simp [f,Finset.sum_add_distrib],fun u => (S.floor u).trans (up u),?_,
    S.noA,S.fix⟩
  intro u j
  apply Safe.mono _ (up u)
  by_cases e : j = l
  · rw [e,plus]; exact check _
  rw [stable _ e]
  exact S.fair u j

theorem ready (D : Frame P A F w T) (rem : (∑ u,k u) < T)
    (l : ι) (pay : ∀ u, BidFirst.bill P u (line A k l) ≤ owns P A k π u)
    (block : 0 < A l 0 → ∀ u ∈ P.G,
      BidFirst.bill P u (line A k l) + P.rho u ≤ owns P A k π u + 1) :
    Next P A F w k := by
  apply S.append l
  intro u
  unfold Safe
  rw [plus_b]
  refine ⟨add_le_add (pay u) (P.rho_le u),?_⟩
  intro c hp
  rcases BidFirst.labels.cover c with rfl|rfl|rfl
  · by_cases g : u ∈ P.G
    · exact block (by simpa [line,parcel,single] using hp) u g
    exact add_le_add (pay u) (rhoF g)
  · simpa [BidFirst.row] using add_le_add (pay u) (le_refl (P.rho u))
  have eq := D.titles l (by simpa [line,parcel,single] using hp)
  have maxk : k l < T :=
    (Finset.single_le_sum (s := Finset.univ) (f := k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)).trans_lt rem
  rw [value_line,eq,cb_bill,Nat.cast_zero]
  have guard : (T : ℝ)*P.rho u ≤ owns P A k π u := (D.guard u).trans (S.floor u)
  simp only [BidFirst.row,show (2 : Good) ≠ 0 by decide,show (2 : Good) ≠ 1 by decide,if_false]
  linarith only [guard,mul_le_mul_of_nonneg_right
    (show (k l : ℝ)+1 ≤ T by exact_mod_cast maxk) (P.rho_pos u).le]

end State

theorem Frame.finish (D : Frame P A F w T) (initial : State P A F w (fun _ => 0) (Equiv.refl ι))
    (move : ∀ k π, (∑ u,k u) < T → State P A F w k π → Normal P A F k π → Next P A F w k) :
    Solvable P.v P.s := by
  have all (m : ℕ) (le : m ≤ T) : ∃ k π, (∑ u,k u) = m ∧ State P A F w k π := by
    induction m with
    | zero => exact ⟨_,_,by simp,initial⟩
    | succ m ih =>
      obtain ⟨k,π,sum,st⟩ := ih (by omega)
      obtain ⟨π',st',N⟩ := st.settle D
      obtain ⟨y,w,eq,g⟩ := move k π' (by omega) st' N
      exact ⟨y,w,by omega,g⟩
  obtain ⟨k,π,tot,S⟩ := all T le_rfl
  let Y := fun u => line A k (π u)
  have sum : supply Y = supply A + parcel T 1 := by
    funext c
    have eq : ∑ u,Y u c = ∑ l,line A k l c := Equiv.sum_comp π (fun l => line A k l c)
    rw [supply,eq]
    by_cases e : (1 : Good) = c <;> simp [line,parcel,e,Finset.sum_add_distrib,tot,supply]
  refine close (Y := Y) (l := 0) ?_ ?_ ?_ (fun u v => S.fair u (π v))
  · simpa [sum,parcel] using D.first
  · simpa [sum,parcel] using D.second
  · simpa [sum,parcel] using D.third

end EFX.Board.Narrow
