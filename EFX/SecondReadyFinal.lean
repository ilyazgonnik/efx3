import EFX.SecondReadyPush
import EFX.SecondReadyWalk
import EFX.SecondReadySinks

noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {D : Layout ι} {T : Finset ι} {Y Z : Allocation ι}

variable {S : Finset ι}

namespace Final
variable (H : Final P D q t h d k n T Y) (R : Pool P D k b m Z)
include H R

theorem take_post (cap : k+1 ≤ ⌊h⌋₊) (pay : Pay P (k+1) Z)
    (sub : S ⊆ eligible P q t h Z)
    (order : ∀ u ∈ S, ∀ v ∈ eligible P q t h Z, v ∉ S →
      BidFirst.bill P u (Z v) ≤ BidFirst.bill P u (Z u)) :
    Post P D q t h k (takeB Z S) := by
  have nz (u) (s : u ∈ S) : 0 < Z u 1 := (eligible_iff.mp (sub s)).1.2
  have lo (u) (f : u ∉ P.G) : base P q t h u ≤ BidFirst.bill P u (takeB Z S u) := by
    rw [takeB]
    split
    · rename_i s
      rw [erase_value (nz _ s)]
      exact le_sub_iff_add_le.mpr (eligible_iff.mp (sub s)).2
    exact (H.minimal f).trans (R.paid u f)
  have high : Pay P k (takeB Z S) := by
    intro u f
    rw [takeB]
    split
    · rename_i s
      rw [erase_value (nz _ s)]
      have e := pay u f
      rw [Nat.cast_succ] at e
      linarith only [e]
    exact R.pay u f
  refine ⟨?_,fun u g v f => safe_take nz (R.outside u g v f),lo,high⟩
  intro u f v fv
  by_cases us : u ∈ S
  · by_cases vs : v ∈ S
    · rw [takeB,if_pos us,takeB,if_pos vs,erase_value (nz _ us)]
      exact safe_erase (nz _ vs) (R.safe u f v fv)
    rw [show takeB Z S v = Z v from if_neg vs]
    rcases R.shape v fv with reg|cb
    · obtain ⟨zero,small⟩ := H.shape b R.time.cap _ reg
      by_cases e : v ∈ eligible P q t h Z
      · apply safe_whole f zero
        rw [takeB,if_pos us,erase_value (nz _ us),sub_add_cancel]
        exact order u us v e vs
      apply Safe.mono _ (lo u f)
      apply small _ u f
      by_cases pos : 0 < Z v 1
      · exact Or.inr (H.eligible_or R pay (holding_iff.mpr ⟨fv,pos⟩) e).2
      exact Or.inl (Nat.eq_zero_of_not_pos pos)
    rw [cb]
    exact title_paid f cap (lo u f) (high u f)
  rw [show takeB Z S u = Z u from if_neg us]
  exact safe_take nz (R.safe u f v fv)

/-- Choose the returners among agents who still pay their permanent floor.
Order is enforced only between returned and retained eligible B positions. -/
theorem borrow (cap : k+1 ≤ ⌊h⌋₊) (pay : Pay P (k+1) Z) (count : c ≤ m) :
    ∃ W, Post P D q t h k W ∧ supply W + parcel c 1 = supply Z ∧
      ∀ u ∈ P.G, W u = Z u := by
  let E := eligible P q t h Z
  obtain ⟨π,S,off,up,sub,size,ord⟩ := sinks E (fun u v => BidFirst.bill P u (Z v))
    c (count.trans (H.enough R pay))
  have fe (u) (mem : u ∈ E) : u ∉ P.G := (eligible_iff.mp mem).1.1
  have fi : ∀ u ∉ P.Gᶜ, π u = u := fun u no =>
    off _ (fun mem => no (Finset.mem_compl.mpr (fe _ mem)))
  have eq : eligible P q t h (Z ∘ π) = E := by
    ext u
    by_cases mem : u ∈ E
    · have im : π u ∈ E := by
        by_contra out
        have e := π.injective (off _ out)
        exact out (by rw [e]; exact mem)
      exact iff_of_true (eligible_iff.mpr ⟨⟨fe _ mem,(eligible_iff.mp im).1.2⟩,
        (eligible_iff.mp mem).2.trans (up u)⟩) mem
    rw [eligible_iff,Function.comp_apply,off _ mem]
    exact eligible_iff.symm
  have W := R.shuffle fi up
  have now : Pay P (k+1) (Z ∘ π) := fun u f => (pay u f).trans (up u)
  refine ⟨takeB (Z ∘ π) S,H.take_post W cap now (by rwa [eq]) (by rw [eq]; exact ord),?_,?_⟩
  · have ok : ∀ u ∈ S, 0 < (Z ∘ π) u 1 := by
      intro u mem
      have hit : u ∈ eligible P q t h (Z ∘ π) := by rw [eq]; exact sub mem
      exact (eligible_iff.mp hit).1.2
    rw [← size,take_supply ok,swap_supply]
  intro u g
  have no : u ∉ S := fun mem => fe _ (sub mem) g
  rw [takeB,if_neg no,Function.comp_apply,fixedF fi g]

end Final

theorem discharge (L : Rules P D) (Q : State P D k n Y)
    (H : Final P D q t h d k n T Y) (lt : n < D.fuel)
    (post : Post P D q t h k Z) (same : ∀ v ∈ P.G, Z v = D.base k v)
    (sub : S ⊆ P.G) (inside : ∀ u ∈ P.G, ∀ v ∈ P.G, Safe P u
      (BidFirst.bill P u (addB (D.base k) S u)) (addB (D.base k) S v))
    (stock : supply Z + parcel c 1 = supply Y + parcel (titles P Y).card 1 + parcel b 1)
    (balance : (titles P Y).card + b + S.card = D.fuel-n + c) : Solvable P.v P.s := by
  refine BidFirst.Shifted.close ?_ ?_ ?_ (H.push Q L lt post same sub inside)
  · have a := congrFun stock 0
    simp [parcel] at a
    rw [step_stock]
    simp [parcel,a,H.A]
  · have a := congrFun stock 1
    simp [parcel] at a
    rw [step_stock,Pi.add_apply]
    simp only [parcel,if_true]
    have := H.B
    omega
  · have a := congrFun stock 2
    simp [parcel] at a
    rw [step_stock]
    simp [parcel,a,H.C]

/-- The last incomplete layer. First give every F title its next B, then
run ordinary sources within the remaining budget. If common payment
returns with fuel left over, recover whole B units from eligible F holders
and complete the whole G layer. -/
theorem finish (L : Rules P D) (Q : State P D k n Y)
    (final : Final P D q t h d k n T Y) (pay : Pay P k Y)
    (high : T.card + (titles P Y).card < D.fuel-n)
    (low : D.fuel-n < P.G.card) : Solvable P.v P.s := by
  let cap := D.fuel - n - (T.card + (titles P Y).card)
  have lt : n < D.fuel := by omega
  obtain ⟨e,W,le,R,stock,off,stop⟩ :=
    (final.begin L Q lt pay).walk L cap (by unfold cap; omega)
  rw [step_stock] at stock
  have same (v) (g : v ∈ P.G) : W v = D.base k v := by
    have no : v ∉ titles P Y := fun c =>
      Finset.mem_compl.mp (Finset.mem_filter.mp c).1 g
    rw [off v g,addB,if_neg no,Q.exactG v g]
  rcases stop with done|ready
  · refine discharge (b := e) (c := 0) L Q final lt (final.rest R) same final.guard.sub
      final.guard.inside (by simpa using stock) ?_
    unfold cap at *
    omega
  let need := (P.G \ T).card + e - cap
  have card := Finset.card_sdiff_of_subset final.guard.sub
  have enough : need ≤ (P.G \ T).card := by unfold need; omega
  obtain ⟨V,post,supply,same'⟩ := final.borrow R (final.next_cap lt L Q) ready enough
  refine discharge (c := need) (b := e) L Q final lt post
    (fun v g => (same' v g).trans (same v g)) (Finset.Subset.refl _)
    (fun _ gu _ gv => final.inner Q L lt pay gu gv) (supply.trans stock) ?_
  unfold need cap
  omega

end EFX.Board.Selection.Last
