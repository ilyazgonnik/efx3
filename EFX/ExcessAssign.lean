import EFX.ExcessFrame
import EFX.PromoteData

noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Z A B : Finset ι} {Y : Allocation ι}

variable {saved bonus : ℕ}

def fullNeed (P : Board ι) (q : ℕ) (h a : ℝ) (i : ι) :=
  (⌈h⌉₊ : ℝ)-q+ell q h a+q*P.rho i

omit [DecidableEq ι] in
theorem from_bonus (S : Support P q t h X a) (high : (q:ℝ)+1 ≤ h+a)
    (f : u ∉ P.G) : fullNeed P q h a u ≤ h+P.surplus q t h u+P.rho u := by
  have x := Nat.ceil_lt_add_one (show 0 ≤ h - ((q:ℝ)-a) by linarith only [high])
  unfold fullNeed ell
  linarith only [x,S.lower u f]

omit [DecidableEq ι] in
theorem from_floor (rounded : ∀ v ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho v)+P.surplus q t h v)
    (f : u ∉ P.G) : fullNeed P q h a u ≤ (⌈h⌉₊:ℝ)+P.surplus q t h u := by
  unfold fullNeed
  linarith only [rounded u f]

/-- Choose the transfer count c. If the initial bid is too small, substitute
a single additional A companion and move the released B to the bidder. -/
theorem assign (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (D : AdjustedFunded P q t h X r a saved bonus l w m)
    (cap : m+bonus ≤ (P.Gᶜ ∩ owners X).card + (positiveG P q t h X a).card)
    (gap : (positiveG P q t h X a).card < m+bonus)
    (room : bonus ≤ (positiveG P q t h X a).card)
    (high : (q:ℝ)+1 ≤ h+a)
    (rounded : ∀ v ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho v)+P.surplus q t h v)
    (probe : Probe P q t h w y d) (short : w-y ≤ min m (P.Gᶜ ∩ owners X).card) :
    ∃ c k Z A B, Frame P q t h X a w y k d Z A B ∧
      c + bonus ≤ (positiveG P q t h X a).card ∧
      A.card + m = (P.Gᶜ ∩ owners X).card + c ∧
      k + B.card = w ∧
      (c + bonus < (positiveG P q t h X a).card →
        A.card + B.card = (P.Gᶜ ∩ owners X).card ∧
        fullNeed P q h a d ≤ BidFirst.bill P d (ab (⌈h⌉₊-P.bidD q t h w) k)) := by
  let c := min ((positiveG P q t h X a).card - bonus) (m-(w-y))
  have mn : m ≤ (P.Gᶜ ∩ owners X).card + c := by unfold c; omega
  have small := probe.small
  have bc : c + bonus ≤ (positiveG P q t h X a).card := by unfold c; omega
  have limit : c ≤ m-(w-y) := min_le_right _ _
  have eq (lt : c + bonus < (positiveG P q t h X a).card) : c + (w-y) = m := by
    unfold c at *
    omega
  have test : Window P q t h X a w := ⟨D.bound,D.limit E⟩
  by_cases ok : c+bonus < (positiveG P q t h X a).card →
      fullNeed P q h a d ≤ BidFirst.bill P d (ab (⌈h⌉₊-P.bidD q t h w) y)
  · obtain ⟨Z,A,B,T,ac,bb⟩ := choose_seats E a probe.donor
      (show (P.Gᶜ ∩ owners X).card+c-m+(w-y) ≤ (P.Gᶜ ∩ owners X).card by omega)
    refine ⟨c,y,Z,A,B,⟨T,probe,small,Or.inl rfl⟩,bc,by omega,by omega,fun lt => ⟨?_,ok lt⟩⟩
    have := eq lt
    omega
  push Not at ok
  obtain ⟨lt,miss⟩ := ok
  have e := eq lt
  have ylt : y < w := by omega
  have less : P.bidH q t h y < P.bidD q t h w := by
    rw [ab_bill,Nat.cast_sub (bound E test)] at miss
    linarith only [miss,probe.wins,from_floor rounded probe.donor]
  have pos : 0 < y := by
    have step : 0 < P.bidD q t h w := by exact_mod_cast (E.bidH_nn y).trans_lt less
    exact step.trans_le probe.order
  obtain ⟨Z,A,B,T,ac,bb⟩ := choose_seats E a probe.donor
    (show (P.Gᶜ ∩ owners X).card+(c+1)-m+(w-(y+1)) ≤ (P.Gᶜ ∩ owners X).card by omega)
  have all : A.card+B.card = (P.Gᶜ ∩ owners X).card := by omega
  refine ⟨c+1,y+1,Z,A,B,⟨T,probe,ylt,Or.inr ⟨rfl,pos,less.le,all⟩⟩,
    by omega,by omega,by omega,fun _ => ⟨all,?_⟩⟩
  have b := probe.reaches E test
  rw [ab_bill] at b
  rw [ab_bill,Nat.cast_add,Nat.cast_one]
  linarith only [b,from_bonus S high probe.donor]

end EFX.Board.Selection.Excess
