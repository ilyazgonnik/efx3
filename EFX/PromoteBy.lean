import EFX.PromotePositive
import EFX.PromoteLimit
import EFX.Nonpositive
import EFX.DirectFinish

/-! A promoted second crossing below the repair threshold. -/
noncomputable section
namespace EFX.Board.Selection
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l m n w R y z b e k saved : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {V : Finset ι}


theorem after_failure_by (L : Frame P q t h X i j r a l w b m)
    (M : Mode P q t h X i j r a)
    (high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ q+t) (above : (q:ℝ)<h)
    (choice : a=0 ∨ P.s 0 < P.originalCost q t h X)
    (low : a=0 ∨ ∀ u ∈ P.G, (w:ℝ)*P.rho u ≤ (w:ℝ)-a + BidFirst.net P q t h X a u)
    (sel : Selected P q t h X a b d z) (depth : b < z) (left : z+m+P.s 2 < w)
    (bp : 0 < (promote P q h X a).card) (wide : 2 ≤ ⌈h-((q:ℝ)-a)⌉₊) (paid : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ < (P.Gᶜ ∩ owners X).card)
    (small : w ≤ P.G.card → w < b+1+m+(P.G ∩ owners X).card+(uppers X).card)
    (fail : (promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ + P.bidD q t h (w-(promote P q h X a).card) < b+1+m+(P.Gᶜ ∩ owners X).card)
    (run : ∀ s (H : Last.Launch L d z s (promote P q h X a)),
      ((P.G \ H.T).card ≤ s + (P.Gᶜ ∩ owners X).card ∨
       H.D.fuel ≤ H.T.card + (P.Gᶜ ∩ owners X).card) → Solvable P.v P.s) :
    Solvable P.v P.s := by
  by_contra no
  rcases le_or_gt m ((promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊) with used|leftover
  · rcases After.close_low L M high bare above choice low sel depth left bp wide paid
      small fail used no with got|⟨y,x,strong,balance,lower,upper,pay⟩
    · rcases got with ⟨n,y,cnt,pos,ny,cap,pr,hi,room⟩|⟨cnt,lt,lo,hi⟩
      · exact no (direct L high bare cnt pos ny cap pr hi room)
      exact no (all_bid L high bare cnt lt lo hi)
    exact no (replacement_nonpositive M high bare strong balance lower upper pay)
  have H := After.launch L high bare sel depth left bp paid leftover
  exact no (run _ H (After.launch_room L M H bare above choice low bp paid small fail no))

end EFX.Board.Selection
