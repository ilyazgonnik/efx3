import EFX.SecondReadyPlain
import EFX.SecondReadyStop
import EFX.LongLastStocks

noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w z m k l s n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {L : Frame P q t h X i j r a l w b m}
variable {U : Finset ι}

theorem run (H : Launch L d z s U)
    (room : (P.G \ H.T).card ≤ s + (P.Gᶜ ∩ owners X).card ∨
      H.D.fuel ≤ H.T.card + (P.Gᶜ ∩ owners X).card) : Solvable P.v P.s := by
  obtain ⟨Y,initial,A,B,C⟩ := H.launch
  change supply Y 0 + l*P.Gᶜ.card = P.s 0 at A
  change supply Y 1 + H.D.fuel + l*P.G.card = P.s 1 at B
  obtain ⟨k,n,Z,Q,stock,left⟩ := Flow.run H.rules H.proper initial
  refine H.stop Q H.tiny_ok left room ?_ ?_ ?_
  · simp [stock,parcel,A]
  · simp only [stock,Pi.add_apply,parcel,if_true]
    have := Q.cap
    omega
  simp [stock,parcel,C]

theorem plain (L : Frame P q t h X i j r a l w b m)
    (sel : Selected P q t h X a b d z) (depth : b < z) (left : z+m+P.s 2 < w)
    (high : (q:ℝ)+1 ≤ h+a) (ready : (q:ℝ)+t < h ∨
      ∀ u ∈ P.G, X u = some false → P.R u ≤ (⌈h+a-q⌉₊ : ℝ))
    (ellBound : ell q h a ≤ (b:ℝ)+m)
    (paid : (positiveG P q t h X a).card + P.bidD q t h (w-P.G.card) <
      b+1+m+(P.Gᶜ ∩ owners X).card) : Solvable P.v P.s := by
  have H := plain_launch L sel depth left high ready ellBound
  exact run H (plain_room H (by simpa using paid))

end EFX.Board.Selection.Last