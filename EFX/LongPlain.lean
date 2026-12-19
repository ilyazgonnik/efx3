import EFX.LongFinish
import EFX.ExcessOffer
import EFX.ExcessLong

/-! The ready, long branch of an ordinary many-C transfer. -/
noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Y : Allocation ι} {A B : ι → ℕ}


theorem lower_positive (high : (q:ℝ)+1 ≤ h+a) (g : v ∈ P.G) (e : X v = some false) :
    0 < height P q t h X a v := by
  rw [height,if_pos ⟨g,by simp [e]⟩,rate,if_pos e]
  exact Nat.ceil_pos.mpr (by linarith only [high])

theorem bare_upper (high : (q:ℝ)+1 ≤ h+a) (g : v ∈ P.G) (nc : X v ≠ none)
    (zero : height P q t h X a v = 0) : X v = some true ∧ h ≤ (q : ℝ)+t := by
  have ue : X v = some true := by
    cases e : X v with
    | none => exact (nc e).elim
    | some z =>
      cases z
      · have := lower_positive (t:=t) high g e
        omega
      rfl
  rw [height,if_pos ⟨g,nc⟩,rate,if_neg (by simp [ue])] at zero
  exact ⟨ue,le_of_not_gt (fun p => (Nat.ceil_pos.mpr (sub_pos.mpr p)).ne' zero)⟩

theorem long_ready (high : (q:ℝ)+1 ≤ h+a)
    (ready : (q:ℝ)+t<h ∨ ∀ v ∈ P.G, X v = some false → P.rho v ≤ ⌈h-((q:ℝ)-a)⌉₊)
    (G : ∀ v ∈ P.G, Y v = transfer P q t h X a ∅ v)
    (g : v ∈ P.G) (nc : X v ≠ none) (zero : height P q t h X a v = 0) :
    bcount P q X v = q+1 ∧ ∀ u ∈ P.G, X u ≠ none →
      ((q : ℝ)+1+1)*P.rho u ≤ BidFirst.bill P u (Y u) := by
  obtain ⟨upper,le⟩ := bare_upper high g nc zero
  refine ⟨by simp [bcount,g,Jump.b,upper],?_⟩
  intro u gu c
  rw [G _ gu,transfer,if_neg c,ab_bill]
  have ok := ready.resolve_left le.not_gt
  cases e : X u with
  | none => exact (c e).elim
  | some z =>
    cases z
    · have p := ok u gu e
      simp [dropA,height,rate,gu,e,flag,bcount,Jump.b]
      linarith only [p]
    simp [dropA,flag,bcount,Jump.b,e,gu]

theorem ordinary_room (E : P.Event q t h X i j r) (g : v ∈ P.G) (c : X v ≠ none)
    (rem : 2 ≤ n) (one : 1 ≤ k) (used : (k-1)*P.G.card < n) : k+1 ≤ n := by
  have two : 2 ≤ P.G.card := by
    have ne : v ≠ i := fun e => c (e ▸ E.winner)
    have sub : ({v,i} : Finset ι) ⊆ P.G := by
      intro u c
      rcases Finset.mem_insert.mp c with rfl|m
      · exact g
      rw [Finset.mem_singleton.mp m]; exact E.inside
    simpa [ne] using Finset.card_le_card sub
  have e := Nat.mul_le_mul_left (k-1) two
  omega

theorem long (M : Mode P q t h X i j r a) (D : Transfer P q t h X r a l w m)
    (gap : (positiveG P q t h X a).card < m) (high : (q:ℝ)+1 ≤ h+a)
    (u : ∀ v ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho v)+P.surplus q t h v)
    (probe : Probe P q t h w y d) (long : m < w-y)
    (ready : (q:ℝ)+t<h ∨ ∀ v ∈ P.G, X v = some false → P.rho v ≤ ⌈h-((q:ℝ)-a)⌉₊)
    (depth : ell q h a = 0 ∨ ell q h a < P.bidD q t h w) :
    Solvable P.v P.s := by
  obtain ⟨Z,A,Y,T,ac,G,F,own,safe,sa,sb,sc⟩ := long_start M D gap high u probe long ready depth
  have guard := long_guard M D gap high u probe long ready depth
  have L : Released P q t h X a ∅ := ⟨Finset.empty_subset _,by simp⟩
  have size : w + P.G.card ≤ q := by have := D.stock; have := M.bound; omega
  have O : LongOffer P q t h X a w (w-y) (height P q t h X a) (bcount P q X) Y := by
    refine ⟨D.bound,size,Nat.sub_le _ _,plain_count T ac gap G F,?_,promoted_fslot probe F,
      safe,?_,?_,?_,fun _ g => long_ready high ready G g,?_,?_⟩
    · intro v g
      simp [G v g,transfer,gslot,dropA,flag]
    · intro v f
      simpa [netF _ _ _ _ _ f] using own v
    · intro v g
      rw [G _ g]
      simpa [flag] using L.own M.toEvent g
    · intro v g c
      exact M.toEvent.book.depth.trans (b_bounds g c q).1
    · intro k one left v f b g c
      have gp : 0 < P.G.card := Finset.card_pos.mpr ⟨i,M.inside⟩
      have last : (k-1)*P.G.card < w-y := lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right (by omega) gp) left
      exact guard v f b g c _ (ordinary_room M.toEvent g c (by omega) one last)
    intro k one left v f b g c _
    exact guard v f b g c _ (ordinary_room M.toEvent g c (by omega) one left)
  exact O.solve M sa sb sc

end EFX.Board.Selection.Excess

