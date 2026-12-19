import EFX.NarrowProfile

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

variable {Z : Finset ι} {k : ι → ℕ} {π : Equiv.Perm ι} {c y : ℕ}

omit [Fintype ι] in
theorem perm_closed {F : Finset ι} (inward : ∀ l ∈ F, π l ∈ F) (u : ι) :
    π u ∈ F ↔ u ∈ F := by
  have sub : F.image π ⊆ F := Finset.image_subset_iff.mpr inward
  have eq := Finset.eq_of_subset_of_card_le sub (Finset.card_image_of_injective _ π.injective).ge
  refine ⟨?_,inward _⟩
  intro a
  obtain ⟨x,m,e⟩ := Finset.mem_image.mp (show π u ∈ F.image π by rwa [eq])
  rw [← π.injective e]; exact m

structure Found (L : P.Ladder q t h X i j r a p d) (n R : ℕ) (Z : Finset ι)
    (b : ι) (z : ℕ) (k : ι → ℕ) (π : Equiv.Perm ι) (c y : ℕ) : Prop
    extends Profile L n R Z b z k π c y where
  incident : ∃ l, 0 < row0 P q Z b n z l 0 ∧ ∀ u ∉ P.G,
    BidFirst.bill P u (line (row0 P q Z b n z) k l) ≤ owns P (row0 P q Z b n z) k π u

namespace Profile
variable (W : Profile L n R Z b z k π c y)
include W

theorem lock (live : (upper P Z).Nonempty)
    (pay : ∀ u ∈ active P Z, ((q : ℝ)+1+y)*P.rho u ≤ owns P (row0 P q Z b n z) k π u) :
    c ≤ y ∧ ∀ u ∈ P.G, π u ∈ P.G := by
  obtain ⟨u,bad⟩ := W.u_source live
  have e : u ∈ P.G ∩ Z := by
    by_contra! ne
    exact bad.not_ge (pay _ (Finset.mem_compl.mpr ne))
  obtain ⟨g,cg⟩ := Finset.mem_inter.mp e
  have t : c ≤ y := le_of_not_gt (fun t => bad.not_ge (W.to_upper g t cg))
  refine ⟨t,?_⟩
  intro l lg
  by_cases lc : l ∈ Z
  · rwa [W.toRun.fixed lg lc]
  rcases W.toRun.bare_held lg with m|m
  · have ok := pay l (by simp [active,lc])
    rw [owns,Bare.c_price m,W.c_unif _ m] at ok
    have no := fun e => lc ((W.G _ lg).mpr e)
    linarith only [W.toBase.upper lg no,ok,mul_le_mul_of_nonneg_right
      (show (c : ℝ) ≤ y by exact_mod_cast t) (P.rho_pos l).le]
  exact (Finset.mem_sdiff.mp m).1

theorem restrict (t : c ≤ y) (locked : ∀ u ∈ P.G, π u ∈ P.G) :
    ∃ π', Found L n R Z b z k π' c y := by
  let A := row0 P q Z b n z
  let f := fun u v => BidFirst.bill P u (line A k (π v))
  obtain ⟨σ,fixed,improve,pair,bf,bm,src⟩ := pick P.Gᶜ
    ⟨b,Finset.mem_compl.mpr W.outside⟩ f
  let τ := σ.trans π
  have eq (u : ι) (g : u ∈ P.G) : τ u = π u := by
    show π (σ u) = π u
    rw [fixed _ (by simp [g])]
  have held (u : ι) (g : u ∈ P.G) : τ u ∈ P.G := by rw [eq u g]; exact locked _ g
  have mono (u : ι) : owns P A k π u ≤ owns P A k τ u := improve u
  have S : State P A (active P Z) (wallet P q) k τ := by
    refine ⟨fun u => (W.state.floor u).trans (mono u),
      fun u v => (W.state.fair u v).mono (mono u),?_,?_⟩
    · intro u g; rw [eq u g]; exact W.state.noA _ g
    intro u no
    have g : u ∈ P.G := by by_contra! e; exact no (by simp [active,e])
    rw [eq u g,W.state.fix _ no]
  have hit (u : ι) (e : u ∉ P.G) :
      BidFirst.bill P u (line A k (τ bf)) ≤ owns P A k τ u := src _ (Finset.mem_compl.mpr e)
  have pos : 0 < A (τ bf) 0 := by
    by_contra! h
    have zero := Nat.eq_zero_of_le_zero h
    have outside := Finset.mem_compl.mp bm
    have ng : τ bf ∉ P.G := fun e => outside ((perm_closed held _).mp e)
    have c : τ bf ∈ Z := by
      by_contra! m
      by_cases z : τ bf = b
      · rw [z,show A b = _ from W.toSeats.eqb,ab,BidFirst.labels.fst] at zero
        exact (Nat.sub_pos_of_lt W.toBare.rank).ne' zero
      simp [A,row0,seat,ng,m,z,ab,BidFirst.labels.fst] at zero
    apply W.stuck
    apply S.ready W.toBare.frame W.stock (τ bf) _ (fun nz => (nz.ne' zero).elim)
    intro u
    by_cases g : u ∈ P.G
    · unfold A; rw [Bare.c_price c,W.c_unif _ c]
      exact (W.to_title g t).trans (mono u)
    exact hit u g
  refine ⟨τ,⟨⟨W.toBare,W.stock,S,?_,W.stuck⟩,W.c_unif,W.u_unif,W.empty⟩,τ bf,pos,hit⟩
  refine ⟨fun i _ j _ fi fj => pair _ (Finset.mem_compl.mpr fi) _ (Finset.mem_compl.mpr fj),
    bf,?_,?_⟩
  · have f := Finset.mem_compl.mp bm
    simp [active,f]
  intro u _ g
  exact hit _ (fun m => pos.ne' (g m))

theorem find : ∃ π', Found L n R Z b z k π' c y := by
  obtain ⟨l,_,src⟩ := W.normal.2
  by_cases zero : row0 P q Z b n z (π l) 0 = 0
  · have all (u : ι) (m : u ∈ active P Z) := src _ m (fun _ => zero)
    rcases Bare.split (P := P) (Z := Z) (b := b) (π l) with t|g|p|e
    · obtain ⟨u,m,bad⟩ := W.c_source
      have k := all _ m
      rw [Bare.c_price t,W.c_unif _ t] at k
      exact (bad.not_ge k).elim
    · have live : (upper P Z).Nonempty := ⟨_,g⟩
      obtain ⟨t,locked⟩ := W.lock live (fun u m => by
        have k := all _ m
        rw [Bare.u_price g,W.u_unif _ g] at k; exact k)
      exact W.restrict t locked
    · rw [Bare.p_slot p,ab,BidFirst.labels.fst] at zero; omega
    rw [e,row0,W.toSeats.eqb,ab,BidFirst.labels.fst] at zero
    exact ((Nat.sub_pos_of_lt W.toBare.rank).ne' zero).elim
  refine ⟨π,W,π l,Nat.pos_of_ne_zero zero,?_⟩
  exact fun u f => src _ (by simp [active,f]) (fun g => (f g).elim)

end Profile

end EFX.Board.Narrow
