import EFX.NarrowSlots
import EFX.NarrowFrame

noncomputable section
namespace EFX.Board.Narrow
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n R z m : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d b u v : ι}
variable {L : P.Ladder q t h X i j r a p d}

variable {Z : Finset ι} {k : ι → ℕ} {π : Equiv.Perm ι}

abbrev upper (P : Board ι) (Z : Finset ι) := P.G \ Z
abbrev plain (P : Board ι) (Z : Finset ι) (b : ι) := (P.Gᶜ \ Z).erase b
abbrev active (P : Board ι) (Z : Finset ι) := (P.G ∩ Z)ᶜ
abbrev row0 (P : Board ι) (q : ℕ) (Z : Finset ι) (b : ι) (n z : ℕ) := seat P q Z ∅ b n z
abbrev wallet (P : Board ι) (q : ℕ) := fun u => (q : ℝ)*P.rho u

structure Bare (L : P.Ladder q t h X i j r a p d) (n R : ℕ) (Z : Finset ι)
    (b : ι) (z : ℕ) : Prop extends Seats L n R Z ∅ b n z where
  selected : Selected P q t h X a (target h n) b z
  top : ∀ l ∈ plain P Z b, P.rho l ≤ P.rho b

theorem Base.bare (D : Base L n R) (F : First P q t h n R) :
    ∃ Z b z, Bare L n R Z b z := by
  have wt : 0 ≤ target h n := by
    unfold target
    linarith only [ceilGap L.toEvent,show (1 : ℝ) ≤ n by exact_mod_cast D.positive]
  obtain ⟨z,w,le,E,_⟩ := BidFirst.select (L.first_controls D.bound) F wt
    (by have := D.small; omega)
  let val := fun l => (z : ℝ)*P.rho l - L.net l
  obtain ⟨b,f,hi⟩ := Finset.exists_max_image P.Gᶜ val ⟨w,Finset.mem_compl.mpr E.donor⟩
  obtain ⟨Z,S⟩ := roster_exists L.toEvent a (Finset.mem_compl.mp f)
  refine ⟨Z,b,z,⟨D,S,Finset.empty_subset _,by simp,by simpa using le,D.positive⟩,
    ⟨Finset.mem_compl.mp f,E.positive,?_,E.prev,E.side⟩,?_⟩
  · have k : target h n + L.net w ≤ (z : ℝ)*P.rho w := E.meets
    have y := hi w (Finset.mem_compl.mpr E.donor)
    unfold val at y
    change target h n + L.net b ≤ _
    linarith only [k,y]
  intro u um
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp um
  obtain ⟨g,c⟩ := Finset.mem_sdiff.mp m
  have e : L.net u = 0 := S.free _ (Finset.mem_compl.mp g) c ne
  have y := hi u g
  unfold val at y
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < z by exact_mod_cast E.positive)
  linarith only [y,e,L.net_nn b]

namespace Bare
variable (D : Bare L n R Z b z)
include D

theorem nz : n ≤ z := by
  have f := D.selected.donor
  apply BidFirst.reaches.ge L.toEvent (q := q) (t := t) (h := h)
  refine ⟨b,f,?_⟩
  have m := D.selected.meets
  rwa [netF _ _ _ _ _ f] at m

theorem col : i ∈ Z := (D.G i L.inside).mpr L.winner
theorem active_b : b ∈ active P Z := by simp [active,D.outside]
theorem zle : z ≤ R := by simpa using D.countB

omit D in
theorem split (u : ι) : u ∈ Z ∨ u ∈ upper P Z ∨ u ∈ plain P Z b ∨ u = b := by
  by_cases c : u ∈ Z
  · exact Or.inl c
  by_cases g : u ∈ P.G
  · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨g,c⟩))
  by_cases e : u = b
  · exact Or.inr (Or.inr (Or.inr e))
  exact Or.inr (Or.inr (Or.inl (Finset.mem_erase.mpr ⟨e,Finset.mem_sdiff.mpr
    ⟨Finset.mem_compl.mpr g,c⟩⟩)))

theorem low_plain (e : u ∈ plain P Z b) : u ∉ P.G ∧ P.K u ≤ h := by
  obtain ⟨ne,c⟩ := Finset.mem_erase.mp e
  obtain ⟨f,o⟩ := Finset.mem_sdiff.mp c
  have g := Finset.mem_compl.mp f
  have eq := D.free _ g o ne
  have cap := L.first_support.title u
  rw [eq, add_zero] at cap
  exact ⟨g,cap⟩

omit D in
theorem c_slot (e : u ∈ Z) : row0 P q Z b n z u = cb 0 := by simp [row0,seat,e]
omit D in
theorem u_slot (e : u ∈ upper P Z) : row0 P q Z b n z u = ab 0 (q+1) := by
  obtain ⟨g,c⟩ := Finset.mem_sdiff.mp e
  simp [row0,seat,g,c]
omit D in
theorem p_slot (e : u ∈ plain P Z b) : row0 P q Z b n z u = ab (q+1) 0 := by
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp e
  obtain ⟨f,c⟩ := Finset.mem_sdiff.mp m
  simp [row0,seat,Finset.mem_compl.mp f,c,ne]

omit D in
theorem c_price (e : u ∈ Z) (v : ι) :
    BidFirst.bill P v (line (row0 P q Z b n z) k u) = P.K v + (k u : ℝ)*P.rho v := by
  rw [value_line,c_slot e,cb_bill,Nat.cast_zero,zero_mul,zero_add]
omit D in
theorem u_price (e : u ∈ upper P Z) (v : ι) :
    BidFirst.bill P v (line (row0 P q Z b n z) k u) = ((q : ℝ)+1+k u)*P.rho v := by
  rw [value_line,u_slot e,ab_bill,Nat.cast_zero,zero_add,Nat.cast_add,Nat.cast_one]; ring
omit D in
theorem p_price (e : u ∈ plain P Z b) (v : ι) :
    BidFirst.bill P v (line (row0 P q Z b n z) k u) = q+1+(k u : ℝ)*P.rho v := by
  rw [value_line,p_slot e,ab_bill,Nat.cast_zero,zero_mul,add_zero,Nat.cast_add,Nat.cast_one]

theorem b_price (v : ι) :
    BidFirst.bill P v (line (row0 P q Z b n z) k b) =
      ((q : ℝ)+1-n)+((z : ℝ)+k b)*P.rho v := by
  rw [value_line,row0,D.toSeats.eqb,ab_bill,Nat.cast_sub (D.toSeats.smallE.trans (Nat.le_succ _)),
    Nat.cast_succ]; ring

theorem holder :
    h + L.net b ≤ (q : ℝ)+1-n + (z : ℝ)*P.rho b := by
  have m := D.selected.meets
  unfold target at m
  rw [D.toBase.ceiling,Nat.cast_add,Nat.cast_one] at m
  change _ + L.net b ≤ _ at m
  linarith only [m]

theorem holderC :
    P.K b ≤ (q : ℝ)+1-n + (z : ℝ)*P.rho b :=
  (L.first_support.title _).trans D.holder

theorem rank : n < q+1 := Nat.lt_succ_of_le D.toSeats.smallE
end Bare

end EFX.Board.Narrow
