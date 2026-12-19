import EFX.NarrowProfile

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

variable {Z : Finset ι} {k : ι → ℕ} {π : Equiv.Perm ι} {c y : ℕ}

structure Block (L : P.Ladder q t h X i j r a p d) (n R : ℕ) (Z : Finset ι)
    (b : ι) (z : ℕ) (k : ι → ℕ) (π : Equiv.Perm ι) (c y : ℕ) (l : ι) : Prop
    extends Profile L n R Z b z k π c y where
  positiveA : 0 < row0 P q Z b n z l 0
  fromF : ∀ u ∉ P.G, BidFirst.bill P u (line (row0 P q Z b n z) k l) ≤ owns P (row0 P q Z b n z) k π u

namespace Block
variable {l : ι} (J : Block L n R Z b z k π c y l)
include J

theorem blocker :
    ∃ u ∈ P.G, owns P (row0 P q Z b n z) k π u + 1 <
      BidFirst.bill P u (line (row0 P q Z b n z) k l) + P.rho u := by
  by_contra! ok
  apply J.stuck
  apply J.state.append l
  intro u
  have sum : BidFirst.bill P u (line (row0 P q Z b n z) k l) ≤ owns P (row0 P q Z b n z) k π u := by
    by_cases g : u ∈ P.G
    · linarith only [ok u g,rhoG g]
    exact J.fromF _ g
  have no : row0 P q Z b n z l 2 = 0 := by
    by_contra! ne
    have a : row0 P q Z b n z l = cb 0 := Seats.titles l (Nat.pos_of_ne_zero ne)
    have pos := J.positiveA
    rw [a,cb,BidFirst.labels.fst] at pos
    exact (Nat.lt_irrefl _ pos).elim
  unfold Safe
  rw [plus_b]
  refine ⟨add_le_add sum (P.rho_le _),?_⟩
  intro j pos
  rcases BidFirst.labels.cover j with rfl|rfl|rfl
  · by_cases g : u ∈ P.G
    · exact ok _ g
    exact add_le_add sum (rhoF g)
  · simpa [BidFirst.row] using add_le_add sum (le_refl (P.rho u))
  simp [line,parcel,single,no] at pos

theorem types : l ∈ plain P Z b ∨ l = b := by
  have pos := J.positiveA
  rcases Bare.split (P := P) (Z := Z) (b := b) l with m|m|m|e
  · rw [Bare.c_slot m,cb,BidFirst.labels.fst] at pos; omega
  · rw [Bare.u_slot m,ab,BidFirst.labels.fst] at pos; omega
  · exact Or.inl m
  exact Or.inr e

theorem shape :
    ∃ x y₀ : ℕ, 0 < x ∧ row0 P q Z b n z l = ab x y₀ := by
  rcases J.types with m|e
  · exact ⟨_,_,Nat.succ_pos _,Bare.p_slot m⟩
  exact ⟨_,_,Nat.sub_pos_of_lt J.toBare.rank,by rw [e]; exact J.toSeats.eqb⟩

theorem long {x f : ℕ} (live : (upper P Z).Nonempty) (pos : 0 < x)
    (eq : row0 P q Z b n z l = ab x f) :
    q+1+y ≤ x+(f+k l) := by
  obtain ⟨v,g,bad⟩ := J.blocker
  obtain ⟨w,m⟩ := live
  have non : 0 < line (row0 P q Z b n z) k w 1 := by
    simp [line,Bare.u_slot m,ab,BidFirst.labels.snd,parcel]
  have ok := (J.state.fair v w).2 1 non
  change BidFirst.bill _ _ _ ≤ owns P (row0 P q Z b n z) k π v + _ at ok
  rw [Bare.u_price m,J.u_unif _ m,show BidFirst.row P v 1 = P.rho v by simp [BidFirst.row]] at ok
  rw [value_line,eq,ab_bill] at bad
  have lt : (q : ℝ)+y < (x : ℝ)+(f+k l : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (P.rho_pos v).le
    linarith only [ok,bad,mul_nonneg
      (sub_nonneg.mpr (show (1 : ℝ) ≤ x by exact_mod_cast pos))
      (sub_nonneg.mpr (rhoG g))]
  have l' : q+y < x+(f+k l) := by exact_mod_cast lt
  omega

theorem f_rich (live : (upper P Z).Nonempty) (f : u ∉ P.G) :
    ((q : ℝ)+1+y)*P.rho u < owns P (row0 P q Z b n z) k π u := by
  obtain ⟨x,d,xp,eq⟩ := J.shape
  have high : (q : ℝ)+1+y ≤ (x : ℝ)+((d : ℝ)+k l) := by exact_mod_cast J.long live xp eq
  apply lt_of_lt_of_le _ (J.fromF _ f)
  rw [value_line,eq,ab_bill]
  linarith only [mul_le_mul_of_nonneg_right high (P.rho_pos u).le,
    mul_lt_of_lt_one_right (show 0 < (x : ℝ) by exact_mod_cast xp) (J.toBase.other f)]

theorem group (u : ι) (g : u ∈ P.G) : u ∈ Z ↔ π u ∈ Z := by
  have pre (w : ι) (m : w ∈ upper P Z) : π.symm w ∈ upper P Z := by
    have gu : π.symm w ∈ P.G := by
      by_contra! f
      have ru := J.f_rich ⟨_,m⟩ f
      have yes : π (π.symm w) ∈ upper P Z := by rwa [Equiv.apply_symm_apply]
      exact ru.ne (J.toProfile.u_pay yes).symm
    refine Finset.mem_sdiff.mpr ⟨gu,?_⟩
    intro t
    have e := J.toRun.fixed gu t
    rw [Equiv.apply_symm_apply] at e
    exact (Finset.mem_sdiff.mp m).2 (e.symm ▸ t)
  have sub : (upper P Z).image π.symm ⊆ upper P Z := Finset.image_subset_iff.mpr pre
  have eq := Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_of_injective _ π.symm.injective).ge
  constructor
  · intro e; rwa [J.toRun.fixed g e]
  intro m
  by_contra! out
  have f := Finset.mem_sdiff.mpr ⟨g,out⟩
  obtain ⟨w,bw,ew⟩ := Finset.mem_image.mp
    (show u ∈ (upper P Z).image π.symm by rwa [eq])
  rw [← ew,Equiv.apply_symm_apply] at m
  exact (Finset.mem_sdiff.mp bw).2 m

theorem noC (g : u ∈ P.G) (nz : u ∉ Z) : π u ∈ upper P Z :=
  (J.toRun.bare_held g).resolve_left (fun e => nz ((J.group _ g).mpr e))

theorem order : c ≤ y := by
  by_cases e : (upper P Z).Nonempty
  · obtain ⟨u,h⟩ := J.toProfile.u_source e
    by_contra! lt
    by_cases g : u ∈ P.G
    · by_cases m : u ∈ Z
      · exact h.not_ge (J.toProfile.to_upper g lt m)
      exact h.ne (J.toProfile.u_pay (J.noC g m))
    exact h.not_ge (J.f_rich e g).le
  rw [J.empty e]

theorem loses :
    ∃ u ∉ P.G, owns P (row0 P q Z b n z) k π u < P.K u + c*P.rho u := by
  obtain ⟨u,_,h⟩ := J.toProfile.c_source
  exact ⟨u,fun g => h.not_ge (J.toProfile.to_title g J.order),h⟩

theorem enough : c ≤ k l := by
  obtain ⟨u,g,bad⟩ := J.blocker
  have guar : h + L.net u + c*P.rho u ≤ owns P (row0 P q Z b n z) k π u := by
    by_cases m : u ∈ Z
    · rw [J.toProfile.c_pay g m,L.title ((J.G u g).mp m)]
    rw [J.toProfile.u_pay (J.noC g m)]
    have ne := fun e => m ((J.G _ g).mpr e)
    linarith only [J.toBase.raised g ne,mul_le_mul_of_nonneg_right
      (show (c : ℝ) ≤ y by exact_mod_cast J.order) (P.rho_pos u).le]
  have pay := (J.toBare.safe u l).2 0 J.positiveA
  rw [show BidFirst.row P u 0 = 1 by simp [BidFirst.row]] at pay
  rw [value_line] at bad
  by_contra! le
  linarith only [guar,bad,pay,mul_le_mul_of_nonneg_right
    (show (k l : ℝ)+1 ≤ c by exact_mod_cast le) (P.rho_pos u).le]

end Block

end EFX.Board.Narrow
