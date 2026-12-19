import EFX.NarrowBare

/-! Consequences of a blocked distinguished source. The P positions
must agree in depth, and no F row can currently occupy a U position. -/
noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z c y : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v o : ι}
variable {L : P.Ladder q t h X i j r a p d}
variable {Z : Finset ι} {k : ι → ℕ} {π : Equiv.Perm ι}

structure BlockD (L : P.Ladder q t h X i j r a p d) (n R : ℕ) (Z : Finset ι)
    (b : ι) (z : ℕ) (k : ι → ℕ) (π : Equiv.Perm ι) (c : ℕ) : Prop
    extends Bare L n R Z b z where
  lt : (∑ u,k u) < R-z
  S : State P (row0 P q Z b n z) (active P Z) (wallet P q) k π
  N : Normal P (row0 P q Z b n z) (active P Z) k π
  sameC : ∀ u ∈ Z, k u = c
  enough : c ≤ k b
  src : ∀ u ∉ P.G, BidFirst.bill P u (line (row0 P q Z b n z) k b) ≤
    owns P (row0 P q Z b n z) k π u
  bad : ∃ o ∉ P.G, owns P (row0 P q Z b n z) k π o < P.K o + c*P.rho o
  paid : ∀ u ∈ P.G, P.K u + c*P.rho u ≤ owns P (row0 P q Z b n z) k π u
  width : ∀ u ∈ upper P Z, q+1+k u ≤ q+1-n+(z+k b)
  group : ∀ u ∈ P.G, u ∈ Z ↔ π u ∈ Z
  notP : ∀ l ∈ plain P Z b, ∃ u ∉ P.G, owns P (row0 P q Z b n z) k π u <
    BidFirst.bill P u (line (row0 P q Z b n z) k l)
  gt : P.K b < (q:ℝ)+1-n + (z:ℝ)*P.rho b
  tie : ∀ l ∈ plain P Z b, ∀ c y : ℕ, c ≤ R → y ≤ R →
    P.K l + c*P.rho l ≠ q+1+(y:ℝ)*P.rho l

namespace BlockD
variable (Q : BlockD L n R Z b z k π c)
include Q

theorem limit (v : ι) : k v ≤ R := by
  have e := Finset.single_le_sum (s := Finset.univ) (f := k)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have := Q.lt
  omega

theorem lowC : c ≤ R := Q.enough.trans (Q.limit b)

theorem leP (uv : u ∈ plain P Z b) (vv : v ∈ plain P Z b) : k u ≤ k v := by
  by_contra! lt
  obtain ⟨f,_,env⟩ := Q.notP v vv
  have pos : 0 < line (row0 P q Z b n z) k u 1 := by
    rw [line,Bare.p_slot uv]
    simpa [ab,BidFirst.labels.snd,parcel] using (Nat.zero_le _).trans_lt lt
  have e := (Q.S.fair f u).2 1 pos
  change BidFirst.bill P f _ ≤ owns P (row0 P q Z b n z) k π f + _ at e
  rw [Bare.p_price uv,show BidFirst.row P f 1 = P.rho f by simp [BidFirst.row]] at e
  rw [Bare.p_price vv] at env
  have cmp : (k v : ℝ)+1 ≤ k u := by exact_mod_cast lt
  linarith only [env,e,mul_le_mul_of_nonneg_right cmp (P.rho_pos f).le]

theorem uniform : ∃ y : ℕ, y ≤ R ∧ ∀ u ∈ plain P Z b, k u = y := by
  by_cases existsP : (plain P Z b).Nonempty
  · obtain ⟨v,hv⟩ := existsP
    exact ⟨k v,Q.limit v,fun u h => le_antisymm (Q.leP h hv) (Q.leP hv h)⟩
  exact ⟨0,Nat.zero_le _,fun u h => (existsP ⟨u,h⟩).elim⟩

theorem no_upper (f : u ∉ P.G) : π u ∉ upper P Z := by
  intro g
  have src := Q.src u f
  rw [owns,Bare.u_price g,Q.toBare.b_price] at src
  have e := Q.width _ g
  have er : (q:ℝ)+1+k (π u) ≤ ((q:ℝ)+1-n)+(z+k b : ℝ) := by
    have lt := Q.toBare.rank
    have cast : (q:ℝ)+1+k (π u) ≤ (↑(q+1-n) : ℝ)+(z+k b : ℝ) := by exact_mod_cast e
    rwa [Nat.cast_sub lt.le,Nat.cast_succ] at cast
  have pos : 0 < (q:ℝ)+1-n := sub_pos.mpr (by exact_mod_cast Q.toBare.rank)
  linarith only [src,mul_le_mul_of_nonneg_right er (P.rho_pos u).le,
    mul_lt_of_lt_one_right pos (Q.toBase.other f)]

theorem old_bid : P.K b + (c:ℝ)*P.rho b < owns P (row0 P q Z b n z) k π b := by
  have src := Q.src b Q.outside
  rw [Q.toBare.b_price] at src
  have low : (c:ℝ) ≤ k b := by exact_mod_cast Q.enough
  linarith only [Q.gt,src,mul_le_mul_of_nonneg_right low (P.rho_pos b).le]

theorem valueC (e : π u ∈ Z) :
    owns P (row0 P q Z b n z) k π u = P.K u + (c:ℝ)*P.rho u := by
  rw [owns,Bare.c_price e,Q.sameC _ e]

theorem bidder : π b ∈ plain P Z b ∨ π b = b := by
  rcases Bare.split (P:=P) (Z:=Z) (b:=b) (π b) with col|up|other
  · exact (Q.old_bid.ne (Q.valueC col).symm).elim
  · exact (Q.no_upper Q.outside up).elim
  exact other

theorem old_price (hp : π b ∈ plain P Z b) (s : k (π b) = y) :
    h+(c:ℝ)*P.rho b ≤ (q:ℝ)+1+(y:ℝ)*P.rho b := by
  have top := Q.src b Q.outside
  rw [Q.toBare.b_price,owns,Bare.p_price hp,s] at top
  have low : (c:ℝ) ≤ k b := by exact_mod_cast Q.enough
  linarith only [top,Q.toBare.holder,L.net_nn b,mul_le_mul_of_nonneg_right low (P.rho_pos b).le]

theorem cheaper (big : h+(c:ℝ)*P.rho b ≤ (q:ℝ)+1+(y:ℝ)*P.rho b)
    (uv : u ∈ plain P Z b) :
    P.K u + (c:ℝ)*P.rho u ≤ (q:ℝ)+1+(y:ℝ)*P.rho u := by
  have cap := (Q.toBare.low_plain uv).2
  rcases le_total (c:ℝ) y with hi|lo
  · linarith only [cap,Q.narrow,L.disc,mul_le_mul_of_nonneg_right hi (P.rho_pos u).le]
  linarith only [cap,big,mul_le_mul_of_nonneg_left (Q.top u uv) (sub_nonneg.mpr lo)]

end BlockD
end EFX.Board.Narrow
