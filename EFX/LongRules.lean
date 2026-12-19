import EFX.LongOffer
import EFX.LongAppend

/-! The first full G assignment satisfies the circulation rules. -/
noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Y : Allocation ι} {A B : ι → ℕ}


namespace LongOffer
variable (O : LongOffer P q t h X a w n A B Y)
variable (M : Mode P q t h X i j r a)
variable {e z p : ℕ}

def scheme (_ : LongOffer P q t h X a w n A B Y) : Flow.Layout ι where
  layers := 0
  initial := 1
  fuel := n
  limit := q
  floor u := h + P.surplus q t h u
  base := Excess.gslot X A B
  shape p := regularF h (P.bidD q t h w) w (n-p)
  weight V := if V 0 = 0 then 1 else 0
  count := ∑ u ∈ P.Gᶜ, bareCount Y u

include O

theorem bill_k (g : u ∈ P.G) (_one : 1 ≤ k) :
    BidFirst.bill P u (O.scheme.base k u) =
      BidFirst.bill P u (Y u) + ((k : ℝ)-1)*P.rho u := by
  rw [O.gslot _ g]
  change BidFirst.bill P u (Excess.gslot X A B k u) = _
  by_cases c : X u = none
  · simp [Excess.gslot,c,cb_bill]; ring
  simp [Excess.gslot,c,ab_bill]; ring

theorem large (g : u ∈ P.G) (one : 1 ≤ k) :
    h + net P q t h X a u + (k : ℝ)*P.rho u ≤ BidFirst.bill P u (O.scheme.base k u) := by
  rw [O.bill_k g one]
  linarith only [O.floorG u g]

theorem proper : Flow.Proper P O.scheme := by
  intro k v g
  by_cases c : X v = none
  · left; simp [scheme,Excess.gslot,c]
  right
  simp [scheme,Excess.gslot,c,ab,BidFirst.labels.snd]
  have := O.ordinary _ g c
  omega

include M
theorem g_ordinary (g : u ∈ P.G) (one : 1 ≤ k)
    (cap : z+e ≤ w) (le : e ≤ P.bidD q t h w) :
    Safe P u (BidFirst.bill P u (O.scheme.base k u)) (ab (⌈h⌉₊ - (P.bidD q t h w - e)) z) := by
  have ww : w < q := by
    have := O.size
    have := Finset.card_pos.mpr (show P.G.Nonempty from ⟨i,M.inside⟩)
    omega
  have mx := M.toEvent.bidD_le w
  have high := M.toEvent.bidD_upper w
  rw [target,Nat.cast_succ] at high
  have max := O.bound.strong M.toEvent (Nat.lt_succ_self _) g
  have inc := mul_le_mul_of_nonneg_right
    (show (z : ℝ)+e ≤ w by exact_mod_cast cap) (P.rho_pos u).le
  have cost := mul_le_mul_of_nonneg_left (rhoG g) (Nat.cast_nonneg e (α:=ℝ))
  have ge := O.large g one
  have plus := mul_nonneg (Nat.cast_nonneg k (α:=ℝ)) (P.rho_pos u).le
  have qle := ceilQ M.toEvent
  have sub : P.bidD q t h w - e ≤ ⌈h⌉₊ := by omega
  apply ab_safe
  · intro _
    rw [Nat.cast_sub sub,Nat.cast_sub le]
    linarith only [high,max,inc,cost,ge,plus]
  rw [Nat.cast_sub sub,Nat.cast_sub le]
  linarith only [high,max,inc,cost,ge,plus,rhoG g]

theorem policy : Flow.Rules P O.scheme := by
  have gp : 0 < P.G.card := Finset.card_pos.mpr ⟨i,M.inside⟩
  refine ⟨⟨j,Finset.mem_compl.mpr M.outside⟩,⟨i,M.inside⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 1+n ≤ q
    have := O.size
    have := O.more
    omega
  · intro u _
    exact M.toEvent.book.base_le.trans (le_add_of_nonneg_right (P.surplus_nn q t h u))
  · intro k p H u g
    have ge := O.large g (show 1 ≤ k from H.low)
    have kg := mul_nonneg (Nat.cast_nonneg k (α:=ℝ)) (P.rho_pos u).le
    have pay := M.support.floor M.toEvent u
    rw [← P.rho_in g] at pay
    change (q : ℝ)*P.rho u ≤ _ ∧ _
    exact ⟨by linarith only [pay,ge,kg],by linarith only [M.support.title u,ge]⟩
  · intro V; simp [scheme,single]
  · intro z p le V mem
    change regularF h (P.bidD q t h w) w (n-p) V
    change regularF h (P.bidD q t h w) w (n-z) V at mem
    rcases mem with ⟨b,c,e⟩|⟨b,c,e⟩
    · exact Or.inl ⟨b,by omega,e⟩
    exact Or.inr ⟨b,by omega,e⟩
  · intro k p H lt V mem
    change p < n at lt
    change regularF h (P.bidD q t h w) w (n-p) V at mem
    rcases mem with ⟨b,c,rfl⟩|⟨b,c,rfl⟩
    · rw [ab_step]
      refine ⟨by simp [ab,BidFirst.labels.thd],Or.inl ⟨b+1,by omega,rfl⟩,?_⟩
      intro u g
      exact O.g_ordinary M (e := 0) g H.low (by omega) (Nat.zero_le _)
    rw [ab_step]
    refine ⟨by simp [ab,BidFirst.labels.thd],Or.inr ⟨b+1,by omega,rfl⟩,?_⟩
    intro u g
    simpa using O.g_ordinary M (e := P.bidD q t h w) (z := b+1) g H.low (by omega) le_rfl
  · intro k u _
    change Excess.gslot X A B (k+1) u = Excess.gslot X A B k u + single 1
    by_cases c : X u = none
    · simp [Excess.gslot,c,cb_step]
    simp [Excess.gslot,c,ab_step,add_assoc]
  intro k p H left v g
  by_cases c : X v = none
  · left; simp [scheme,Excess.gslot,c]
  have one : 1 ≤ k := H.low
  have used : (k-1)*P.G.card ≤ p := H.spent
  have le : k*P.G.card ≤ n := by
    change p+P.G.card ≤ n at left
    have eq := congrArg (fun z => z*P.G.card) (Nat.sub_add_cancel one)
    simp only [Nat.succ_mul] at eq
    omega
  right
  intro u f
  left
  simpa only [scheme,Excess.gslot,if_neg c] using O.full k one le u f v g c

omit M in
theorem launch : Flow.State P O.scheme O.scheme.initial 0 Y := by
  refine ⟨⟨le_rfl,by simp,Nat.zero_le _⟩,fun u v => Or.inl (O.safe u v),O.gslot,?_,O.floorF,le_rfl⟩
  intro u f
  exact O.fslot _ f

end LongOffer
end EFX.Board.Selection.Excess

