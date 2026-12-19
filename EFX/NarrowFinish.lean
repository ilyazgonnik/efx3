import EFX.NarrowBlock
import EFX.NarrowRestrict
import EFX.NarrowSecond
import EFX.NarrowDOnly

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

variable {Z : Finset ι} {k : ι → ℕ} {π : Equiv.Perm ι} {c y : ℕ}
variable {Z₀ : Finset ι} {x : ℝ}
namespace Block
variable {l : ι} (J : Block L n R Z b z k π c y l)
include J

theorem cannot_plain (m : l ∈ plain P Z b) : False := by
  have rich (u : ι) (f : u ∉ P.G) :
      (q : ℝ)+1+c*P.rho u ≤ owns P (row0 P q Z b n z) k π u := by
    have h := J.fromF u f
    rw [Bare.p_price m] at h
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show (c : ℝ) ≤ k l by exact_mod_cast J.enough) (P.rho_pos u).le)) h
  have old (u : ι) (n : u ∉ owners X) (f : u ∉ P.G) : P.K u ≤ h := by
    have eq := netOrd L.toEvent a f (fun e => n ((mem_owners X u).mpr e))
    have h := L.first_support.title u
    rwa [eq,add_zero] at h
  have top (u : ι) (n : π u ∈ Z) : u ∈ owners X := by
    by_cases g : u ∈ P.G
    · exact (mem_owners X u).mpr ((J.G u g).mp ((J.group _ g).mpr n))
    by_contra! ne
    have z := rich u g
    rw [owns,Bare.c_price n,J.c_unif _ n] at z
    linarith only [z,old _ ne g,J.narrow,L.disc]
  have sub : Z.image π.symm ⊆ owners X := by
    apply Finset.image_subset_iff.mpr
    intro u m
    exact top _ (by rwa [Equiv.apply_symm_apply])
  have count : (owners X).card = Z.card :=
    (c_count X).symm.trans (L.copies.trans J.quota.symm)
  have eq := Finset.eq_of_subset_of_card_le sub
    (count.trans (Finset.card_image_of_injective _ π.symm.injective).symm).le
  obtain ⟨u,f,bad⟩ := J.loses
  by_cases c : u ∈ owners X
  · rw [← eq] at c
    obtain ⟨l,m,rfl⟩ := Finset.mem_image.mp c
    rw [owns,Equiv.apply_symm_apply,Bare.c_price m,J.c_unif _ m] at bad
    exact (lt_irrefl _ bad)
  linarith only [bad,rich _ f,old _ c f,J.narrow,L.disc]

theorem all_plain (w : ι) (m : w ∈ plain P Z b) :
    ∃ u ∉ P.G, owns P (row0 P q Z b n z) k π u <
      BidFirst.bill P u (line (row0 P q Z b n z) k w) := by
  by_contra! pay
  have W : Block L n R Z b z k π c y w :=
    ⟨J.toProfile,by rw [Bare.p_slot m,ab,BidFirst.labels.fst]; omega,pay⟩
  exact W.cannot_plain m

theorem done (I : P.Input Z₀ x) : False := by
  have e : l = b := J.types.resolve_left J.cannot_plain
  subst l
  have cap (u : ι) (m : u ∈ upper P Z) : q+1 + k u ≤ q+1-n+(z + k b) := by
    rw [J.u_unif u m]
    exact J.long ⟨_,m⟩ (Nat.sub_pos_of_lt J.toBare.rank) J.toSeats.eqb
  exact J.stuck (J.toBare.only J.toBare.frame J.stock J.state J.normal J.c_unif J.enough
    J.fromF J.loses (fun _ g => J.toProfile.to_title g J.order) cap J.group J.all_plain
    (J.toBare.gap I) (J.toBare.tie I))

end Block

theorem Bare.finish (I : P.Input Z₀ x) (D : Bare L n R Z b z) : Solvable P.v P.s := by
  refine D.frame.finish D.boot ?_
  intro k π lt S N
  by_contra no
  have J : Run L n R Z b z k π := ⟨D,lt,S,N,no⟩
  obtain ⟨c,y,W⟩ := J.profile
  obtain ⟨σ,H⟩ := W.find
  obtain ⟨l,live,pay⟩ := H.incident
  have B : Block L n R Z b z k σ c y l := ⟨H.toProfile,live,pay⟩
  exact B.done I

theorem finish (I : P.Input Z₀ x) (D : Base L n R) : Solvable P.v P.s := by
  by_contra no
  rcases D.choice no with first|second|low
  · obtain ⟨Z,b,z,F⟩ := D.bare first
    exact no (F.finish I)
  · exact no (D.secondFinish second)
  exact no (D.lowFinish low)

end EFX.Board.Narrow
