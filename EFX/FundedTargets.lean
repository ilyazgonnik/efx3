import EFX.FundedSeed
import EFX.FundedSource

noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {saved bonus q r b w y m e l : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {Y : Allocation ι} {Z V : Finset ι}
namespace Ready
variable (A : Ready P q t h X i j r a saved bonus b w y m e d Z V Y)
include A

theorem protect_G (g : u ∈ P.G) {c z : ℕ}
    (bound : (c:ℝ) + z*P.rho u ≤ (⌈h⌉₊:ℝ)-b + w*P.rho u) :
    Safe P u (BidFirst.bill P u (funded P h Z V d Y b y u)) (ab c z) := by
  have s := A.side u g
  rw [target,Nat.cast_add,Nat.cast_one] at s
  have le : (c:ℝ) + z*P.rho u ≤ BidFirst.bill P u (funded P h Z V d Y b y u) + 1 := by
    linarith only [s,bound,A.all_G g]
  exact ab_safe (fun _ => le) (le.trans (add_le_add le_rfl (rhoG g)))

theorem protect_donor (u : ι) :
    Safe P u (BidFirst.bill P u (funded P h Z V d Y b y u)) (ab (⌈h⌉₊-b) y) := by
  by_cases g : u ∈ P.G
  · refine A.protect_G g ?_
    rw [Nat.cast_sub A.depth]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast A.yw) (P.rho_pos _).le)
  by_cases eq : u = d
  · subst u
    have e : ((⌈h⌉₊-b:ℕ):ℝ) + y*P.rho d = BidFirst.bill P d (funded P h Z V d Y b y d) := by
      rw [Nat.cast_sub A.depth,A.donor_bill]
    exact ab_safe (fun _ => by rw [e]; exact le_add_of_nonneg_right zero_le_one)
      (by rw [e]; exact le_add_of_nonneg_right (P.rho_pos _).le)
  have le : ((⌈h⌉₊-b:ℕ):ℝ) + y*P.rho u ≤
      BidFirst.bill P u (funded P h Z V d Y b y u) + P.rho u := by
    rw [Nat.cast_sub A.depth]
    linarith only [A.prev u g,A.other_F g eq]
  exact ab_safe (fun _ => le.trans (add_le_add le_rfl (rhoF g))) le

theorem safe (u v : ι) :
    Safe P u (BidFirst.bill P u (funded P h Z V d Y b y u)) (funded P h Z V d Y b y v) := by
  by_cases g : v ∈ P.G
  · exact A.pay_G g u
  have eq : funded P h Z V d Y b y v = (if v ∈ Z then triple 0 1 2 1 0 1
      else if v = d then ab (⌈h⌉₊ - b) y else ab (⌈h⌉₊ + flag V v) 0) := if_neg g
  rw [eq]
  by_cases z : v ∈ Z
  · rw [if_pos z]
    exact ac_safe (((P.one_R u).trans (A.support.one A.toEvent u)).trans (A.paid u))
      ((A.support.title u).trans (A.paid u))
  rw [if_neg z]
  split
  · exact A.protect_donor u
  refine a_safe ?_
  rw [Nat.cast_add]
  by_cases m : v ∈ V
  · rw [flag,if_pos m,Nat.cast_one]
    have epos : 0 < e := A.card ▸ Finset.card_pos.mpr ⟨v,m⟩
    exact add_le_add (A.plus epos u) le_rfl
  rw [flag,if_neg m,Nat.cast_zero,add_zero]
  linarith only [ceilGap A.toEvent,A.paid u,A.support.nn u]

theorem protect_F (f : u ∉ P.G) (off : u ∉ active P Z V) {c z : ℕ}
    (bound : (c:ℝ) + z*P.rho u ≤ h+1+P.surplus q t h u) :
    Safe P u (BidFirst.bill P u (funded P h Z V d Y b y u)) (ab c (z+1)) := by
  have step : (c:ℝ) + ((z+1:ℕ):ℝ)*P.rho u ≤
      BidFirst.bill P u (funded P h Z V d Y b y u) + P.rho u := by
    rw [Nat.cast_succ]
    linarith only [bound,A.outside_F f off]
  exact ab_safe (fun _ => step.trans (add_le_add le_rfl (rhoF f))) step

theorem spill_safe (s : ℕ) (lt : s < w-y) (x : Bundle) (shape_x : shape h b y s x)
    (u : ι) (off : u ∉ active P Z V) :
    Safe P u (BidFirst.bill P u (funded P h Z V d Y b y u)) (x + single 1) := by
  obtain ⟨lower,upper⟩ := A.spill (by omega)
  rw [target,Nat.cast_succ] at upper
  rcases shape_x with ⟨z,le,rfl⟩ | ⟨z,le,rfl⟩
  · rw [ab_step]
    by_cases g : u ∈ P.G
    · refine A.protect_G g ?_
      rw [Nat.cast_sub A.depth]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show z+1 ≤ w by omega)) (P.rho_pos _).le)
    refine A.protect_F g off ?_
    rw [Nat.cast_sub A.depth]
    have lim := (A.toEvent.bidH_ge z g).trans (A.toEvent.bidH_inc (show z ≤ w-1 by omega)).1
    linarith only [lim,upper]
  rw [ab_step]
  by_cases g : u ∈ P.G
  · refine A.protect_G g ?_
    have cap : (z+1:ℕ)+b ≤ w := by have := A.byle; omega
    have extra := mul_le_mul_of_nonneg_right
      (show (((z+1:ℕ)+b:ℕ):ℝ) ≤ w by exact_mod_cast cap) (P.rho_pos u).le
    rw [Nat.cast_add _ b] at extra
    linarith only [extra,le_mul_of_one_le_right (Nat.cast_nonneg b (α := ℝ)) (rhoG g)]
  refine A.protect_F g off ?_
  have lim := (A.toEvent.bidH_superadd z y).trans (A.toEvent.bidH_inc (show z+y ≤ w-1 by omega)).1
  linarith only [lim,lower,upper,A.toEvent.bidH_ge z g]

theorem distribute_all :
    ∃ W, supply W = supply (funded P h Z V d Y b y) + parcel (w-y) 1 ∧
      ∀ u v, Safe P u (BidFirst.bill P u (W u)) (W v) := by
  refine Selection.spill (active P Z V) (shape h b y) (w-y) ⟨d,A.live⟩ ?_ A.safe
    (fun _ m => A.active_shape m) ?_
  · exact fun _ f => Finset.mem_compl.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp f).1).1
  intro s lt x k
  refine ⟨?_,?_,?_,A.spill_safe s lt x k⟩
  · rcases k with ⟨z,le,rfl⟩ | ⟨z,le,rfl⟩
    · exact Or.inl ⟨z,by omega,rfl⟩
    exact Or.inr ⟨z,by omega,rfl⟩
  · rcases k with ⟨z,le,rfl⟩ | ⟨z,le,rfl⟩
    · exact Or.inl ⟨z+1,by omega,ab_step _ _⟩
    exact Or.inr ⟨z+1,by omega,ab_step _ _⟩
  rcases k with ⟨z,le,rfl⟩ | ⟨z,le,rfl⟩ <;> exact BidFirst.labels.thd _ _ _

theorem solve (pay : P.s 0 + saved + m + b =
      cost P q t h X a + l*P.Gᶜ.card + (P.Gᶜ ∩ owners X).card + e)
    (stock : r = w+P.G.card+l*P.G.card+bonus) : Solvable P.v P.s := by
  obtain ⟨W,f,ok⟩ := A.distribute_all
  refine BidFirst.close (Y := W) (l := l) ?_ ?_ ?_ ok
  · rw [f]
    simp only [Pi.add_apply,parcel,show (1:Good) ≠ 0 by decide,if_false,add_zero]
    have := A.a_count
    omega
  · rw [f,Pi.add_apply,A.b_count,A.toEvent.book.stock]
    simp only [parcel,if_true]
    have := A.yw
    omega
  rw [f,Pi.add_apply,A.c_count]
  simp [parcel]

end Ready

theorem Plan.realize (D : Plan P q t h X a b w y (m+bonus) e d)
    (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (G : Adjusted P q t h X a saved bonus m Y)
    (pay : P.s 0 + saved + m + b =
      cost P q t h X a + l*P.Gᶜ.card + (P.Gᶜ ∩ owners X).card + e)
    (stock : r = w+P.G.card+l*P.G.card+bonus) : Solvable P.v P.s := by
  obtain ⟨Z,R⟩ := roster_exists E a D.donor
  have room : e ≤ ((P.Gᶜ \ Z).erase d).card := by
    rw [Finset.card_erase_of_mem R.pos,R.count]
    have := D.room
    omega
  obtain ⟨V,sub,card⟩ := Finset.exists_subset_card_eq room
  have A : Ready P q t h X i j r a saved bonus b w y m e d Z V Y :=
    ⟨E,D,G,S,R,sub,card⟩
  exact A.solve pay stock

end EFX.Board.Selection
