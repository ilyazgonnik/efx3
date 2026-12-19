import EFX.NarrowBoot

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

variable {Z : Finset ι} {k : ι → ℕ} {π : Equiv.Perm ι}
variable {c y : ℕ}

structure Run (L : P.Ladder q t h X i j r a p d) (n R : ℕ) (Z : Finset ι)
    (b : ι) (z : ℕ) (k : ι → ℕ) (π : Equiv.Perm ι) : Prop
    extends Bare L n R Z b z where
  stock : (∑ u,k u) < R-z
  state : State P (row0 P q Z b n z) (active P Z) (wallet P q) k π
  normal : Normal P (row0 P q Z b n z) (active P Z) k π
  stuck : ¬ Next P (row0 P q Z b n z) (active P Z) (wallet P q) k

structure Profile (L : P.Ladder q t h X i j r a p d) (n R : ℕ) (Z : Finset ι)
    (b : ι) (z : ℕ) (k : ι → ℕ) (π : Equiv.Perm ι) (c y : ℕ) : Prop
    extends Run L n R Z b z k π where
  c_unif : ∀ u ∈ Z, k u = c
  u_unif : ∀ u ∈ upper P Z, k u = y
  empty : ¬ (upper P Z).Nonempty → y = c

namespace Run
variable (J : Run L n R Z b z k π)
include J

theorem unpaid (l : ι) (bare : row0 P q Z b n z l 0 = 0) :
    ∃ u, owns P (row0 P q Z b n z) k π u <
      BidFirst.bill P u (line (row0 P q Z b n z) k l) := by
  by_contra! ok
  exact J.stuck (J.state.ready J.toBare.frame J.stock l ok (fun z => (z.ne' bare).elim))

theorem descending (l v : ι)
    (free : row0 P q Z b n z l 0 = 0) (eq : row0 P q Z b n z l = row0 P q Z b n z v) :
    k v ≤ k l := by
  by_contra! small
  obtain ⟨u,h⟩ := J.unpaid l free
  have non : 0 < line (row0 P q Z b n z) k v 1 := by
    simp [line,parcel]; omega
  have ok := (J.state.fair u v).2 1 non
  change BidFirst.bill _ _ _ ≤ owns P (row0 P q Z b n z) k π u + _ at ok
  rw [value_line,eq] at h
  rw [value_line,show BidFirst.row P u 1 = P.rho u by simp [BidFirst.row]] at ok
  linarith only [ok,h,mul_le_mul_of_nonneg_right
    (show (k l : ℝ)+1 ≤ k v by exact_mod_cast small) (P.rho_pos u).le]

theorem profile : ∃ c y, Profile L n R Z b z k π c y := by
  have eq (l v : ι) (a : row0 P q Z b n z l 0 = 0)
      (b : row0 P q Z b n z l = row0 P q Z b n z v) : k v = k l :=
    Nat.le_antisymm (J.descending _ _ a b) (J.descending _ _ (b ▸ a) b.symm)
  refine ⟨k i,?_⟩
  have ct (u : ι) (m : u ∈ Z) : k u = k i := by
    apply eq
    · rw [Bare.c_slot J.toBare.col,cb,BidFirst.labels.fst]
    · rw [Bare.c_slot J.toBare.col,Bare.c_slot m]
  by_cases e : (upper P Z).Nonempty
  · obtain ⟨l,m⟩ := e
    refine ⟨k l,J,ct,?_,fun n => (n ⟨_,m⟩).elim⟩
    intro u um
    apply eq
    · rw [Bare.u_slot m,ab,BidFirst.labels.fst]
    · rw [Bare.u_slot m,Bare.u_slot um]
  exact ⟨k i,J,ct,fun u m => (e ⟨u,m⟩).elim,fun _ => rfl⟩

theorem fixed (g : u ∈ P.G) (c : u ∈ Z) : π u = u := by
  exact J.state.fix u (by simp [active,g,c])

theorem bare_held (g : u ∈ P.G) : π u ∈ Z ∨ π u ∈ upper P Z := by
  have h := J.state.noA _ g
  rcases Bare.split (P := P) (Z := Z) (b := b) (π u) with m|m|m|m
  · exact Or.inl m
  · exact Or.inr m
  · rw [Bare.p_slot m,ab,BidFirst.labels.fst] at h
    omega
  rw [m,row0,J.toSeats.eqb,ab,BidFirst.labels.fst] at h
  exact ((Nat.sub_pos_of_lt J.toBare.rank).ne' h).elim

end Run

namespace Profile
variable (W : Profile L n R Z b z k π c y)
include W

theorem c_pay (g : u ∈ P.G) (m : u ∈ Z) :
    owns P (row0 P q Z b n z) k π u = P.K u + c*P.rho u := by
  rw [owns,W.toRun.fixed g m,Bare.c_price m,W.c_unif _ m]

theorem u_pay (m : π u ∈ upper P Z) :
    owns P (row0 P q Z b n z) k π u = ((q : ℝ)+1+y)*P.rho u := by
  rw [owns,Bare.u_price m,W.u_unif _ m]

theorem c_source :
    ∃ u ∈ active P Z, owns P (row0 P q Z b n z) k π u < P.K u + c*P.rho u := by
  obtain ⟨u,h⟩ := W.toRun.unpaid i (by rw [Bare.c_slot W.toBare.col,cb,BidFirst.labels.fst])
  rw [Bare.c_price W.toBare.col,W.c_unif _ W.toBare.col] at h
  refine ⟨u,?_,h⟩
  by_contra! g
  have e := Finset.mem_inter.mp (by simpa only [active,Finset.mem_compl,not_not] using g : u ∈ P.G ∩ Z)
  exact h.ne (W.c_pay e.1 e.2)

theorem u_source (live : (upper P Z).Nonempty) :
    ∃ u, owns P (row0 P q Z b n z) k π u < ((q : ℝ)+1+y)*P.rho u := by
  obtain ⟨l,m⟩ := live
  obtain ⟨u,h⟩ := W.toRun.unpaid l (by rw [Bare.u_slot m,ab,BidFirst.labels.fst])
  rw [Bare.u_price m,W.u_unif l m] at h
  exact ⟨u,h⟩

theorem to_upper (g : u ∈ P.G) (t : y < c) (m : u ∈ Z) :
    ((q : ℝ)+1+y)*P.rho u ≤ owns P (row0 P q Z b n z) k π u := by
  rw [W.c_pay g m]
  have lt := W.toBase.title g ((W.G u g).mp m)
  linarith only [lt,mul_le_mul_of_nonneg_right
    (show (y : ℝ)+1 ≤ c by exact_mod_cast t) (P.rho_pos u).le]

theorem to_title (g : u ∈ P.G) (t : c ≤ y) :
    P.K u + c*P.rho u ≤ owns P (row0 P q Z b n z) k π u := by
  rcases W.toRun.bare_held g with m|m
  · rw [owns,Bare.c_price m,W.c_unif _ m]
  have no : X u ≠ none := by
    intro e
    rw [W.toRun.fixed g ((W.G u g).mpr e)] at m
    exact (Finset.mem_sdiff.mp m).2 ((W.G u g).mpr e)
  rw [W.u_pay m]
  linarith only [W.toBase.upper g no,mul_le_mul_of_nonneg_right
    (show (c : ℝ) ≤ y by exact_mod_cast t) (P.rho_pos u).le]

end Profile

end EFX.Board.Narrow
