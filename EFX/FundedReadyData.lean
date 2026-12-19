import EFX.SecondReadyData
import EFX.LongActive
import EFX.SecondData
import EFX.IntegerCrossG

noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w z m k l s n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {L : Frame P q t h X i j r a l w b m}
variable {U V : Finset ι}

def post (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (U : Finset ι) (k : ℕ) (v : ι) :=
  if X v = none then cb k else
    ab (if v ∈ U then 0 else height P q t h X a v) (bcount P q X v + flag U v + k)

def bareG (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (U : Finset ι) := P.G \ (positiveG P q t h X a \ U)

def scheme (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (a : ℝ)
    (l b : ℕ) (d : ι) (z s N : ℕ) (U : Finset ι) : Layout ι where
  layers := l
  initial := 0
  fuel := N-z-s
  limit := q
  floor := protectF P q t h d
  base := post P q t h X a U
  shape := active h b z
  weight := weight P
  count := P.Gᶜ.card * (P.Gᶜ.card+1) + s + 1 + (P.Gᶜ ∩ owners X).card

structure Launch (L : Frame P q t h X i j r a l w b m) (d : ι) (z s : ℕ)
    (U : Finset ι) : Prop where
  sel : Selected P q t h X a b d z
  depth : b < z
  high : (q:ℝ)+1 ≤ h+a
  sub : U ⊆ promote P q h X a
  ready : h ≤ q+t → ∀ v ∈ P.G, X v = some false → v ∉ U →
    P.rho v ≤ (⌈h-((q:ℝ)-a)⌉₊:ℝ)
  bare : U.Nonempty → h ≤ q+t
  large : z+m+P.s 2 < w
  save : s+U.card*⌈h-((q:ℝ)-a)⌉₊ = m
  pos : 0 < s
  spare : U.Nonempty → U.card*⌈h-((q:ℝ)-a)⌉₊ < (P.Gᶜ ∩ owners X).card
  discount : ∀ v ∈ P.G, X v = some false → v ∉ U → ell q h a ≤ (b:ℝ)+m

namespace Launch
variable (H : Launch L d z s U)
abbrev D (_H : Launch L d z s U) := scheme P q t h X a l b d z s (w-U.card) U
abbrev T (_H : Launch L d z s U) := bareG P q t h X a U

end Launch
end EFX.Board.Selection.Last
