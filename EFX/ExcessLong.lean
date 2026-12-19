import EFX.ExcessFrame
import EFX.ExcessBound
import EFX.TransferEnd

noncomputable section
namespace EFX.Board.Selection.Excess
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {Z A B : Finset ι} {Y : Allocation ι}

namespace Frame

variable (F : Frame P q t h X a w y k d Z A B)
include F

theorem combined (E : P.Event q t h X i j r) (S : Support P q t h X a)
    (D : Window P q t h X a w)
    (own : ∀ u ∈ P.G, h+net P q t h X a u ≤ BidFirst.bill P u (Y u))
    (inner : ∀ u ∈ P.G, ∀ v ∈ P.G, Safe P u (BidFirst.bill P u (Y u)) (Y v))
    (outer : ∀ u ∉ P.G, ∀ v ∈ P.G, Safe P u (BidFirst.bill P u (F.base u)) (Y v)) :
    (∀ v, h + net P q t h X a v ≤ BidFirst.bill P v (combine P Y F.base v)) ∧
    ∀ u v, Safe P u (BidFirst.bill P u (combine P Y F.base u)) (combine P Y F.base v) := by
  constructor
  · intro v
    by_cases g : v ∈ P.G
    · rw [combine,if_pos g]
      exact own v g
    rw [combine,if_neg g,netF _ _ _ _ _ g]
    exact F.floor E D g
  intro u v
  by_cases g : u ∈ P.G
  · rw [combine,if_pos g,combine]
    split
    · rename_i b
      exact inner u g v b
    exact (F.side E S D g v).mono (own u g)
  rw [combine,if_neg g,combine]
  split
  · rename_i b
    exact outer u g v b
  exact F.internal E S D g v

variable {saved bonus extra : ℕ}

theorem total (E : P.Event q t h X i j r) (D : Window P q t h X a w)
    (pay : P.s 0 + saved + m + P.bidD q t h w =
      cost P q t h X a + l*P.Gᶜ.card + (P.Gᶜ ∩ owners X).card)
    (stock : r = w + P.G.card + l*P.G.card + bonus)
    (ac : A.card + m = (P.Gᶜ ∩ owners X).card + c)
    (bc : k + B.card + extra = w)
    (ya : (∑ u ∈ P.G, Y u 0) + saved + c = ∑ u, height P q t h X a u)
    (yb : (∑ u ∈ P.G, Y u 1) = Jump.B P.G q X + P.G.card + bonus)
    (yc : (∑ u ∈ P.G, Y u 2) = (P.G ∩ owners X).card) :
    supply (combine P Y F.base) 0 + l*P.Gᶜ.card = P.s 0 ∧
    supply (combine P Y F.base) 1 + extra + l*P.G.card = P.s 1 ∧
    supply (combine P Y F.base) 2 = P.s 2 := by
  refine ⟨?_,?_,?_⟩
  · rw [mass,base]
    have u := F.toSeats.stockA (bound E D) k
    unfold cost at pay
    omega
  · rw [mass,base,yb,F.toSeats.stockB,E.book.stock]
    omega
  · have eq : P.Gᶜ ∩ owners X = owners X \ P.G := by ext; simp [and_comm]
    rw [mass,base,yc,F.toSeats.stockC,← E.copies,c_count,eq,Finset.inter_comm P.G,
      Nat.add_comm,Finset.card_sdiff_add_card_inter]

end Frame


theorem long_start (M : Mode P q t h X i j r a) (D : Transfer P q t h X r a l w m)
    (gap : (positiveG P q t h X a).card < m) (high : (q:ℝ)+1 ≤ h+a)
    (_u : ∀ v ∉ P.G, ell q h a ≤ (q:ℝ)*(1-P.rho v)+P.surplus q t h v)
    (probe : Probe P q t h w y d) (long : m < w-y)
    (_ready : (q:ℝ)+t<h ∨ ∀ v ∈ P.G, X v = some false → P.rho v ≤ ⌈h-((q:ℝ)-a)⌉₊)
    (depth : ell q h a = 0 ∨ ell q h a < P.bidD q t h w) :
    ∃ Z A, ∃ Y : Allocation ι, Seats P q t h X a d Z A ∅ ∧ A.card + m = (P.Gᶜ ∩ owners X).card ∧
      (∀ v ∈ P.G, Y v = transfer P q t h X a ∅ v) ∧
      (∀ v ∉ P.G, Y v = slot h (P.bidD q t h w) y d Z A ∅ v) ∧
      (∀ v, h + net P q t h X a v ≤ BidFirst.bill P v (Y v)) ∧
      (∀ u v, Safe P u (BidFirst.bill P u (Y u)) (Y v)) ∧
      supply Y 0 + l*P.Gᶜ.card = P.s 0 ∧ supply Y 1 + (w-y) + l*P.G.card = P.s 1 ∧
      supply Y 2 = P.s 2 := by
  have E := M.toEvent
  let R := transfer P q t h X a ∅
  have L : Released P q t h X a ∅ := ⟨Finset.empty_subset _,by simp⟩
  obtain ⟨Z,A,B,T,ac,bc⟩ := choose_seats E a probe.donor
    (show (P.Gᶜ ∩ owners X).card - m + 0 ≤ (P.Gᶜ ∩ owners X).card by omega)
  have empty := Finset.card_eq_zero.mp bc
  subst B
  have size : A.card + m = (P.Gᶜ ∩ owners X).card := by rw [ac,Nat.sub_add_cancel D.cap]
  have F : Frame P q t h X a w y y d Z A ∅ := ⟨T,probe,probe.small,Or.inl rfl⟩
  have g (v) (mem : v ∈ P.G) : h + net P q t h X a v ≤ BidFirst.bill P v (R v) := by
    unfold R
    linarith only [L.base E mem,rhoG mem]
  have ext (u) (f : u ∉ P.G) : ∀ v ∈ P.G, Safe P u (BidFirst.bill P u (F.base u)) (R v) := by
    have fl := F.floor E (window E D) f
    intro v gv
    refine L.outside E M.support high f _ fl ?_ gv
    intro _
    have c := probe.cap E D (by omega) depth f (show 1 ≤ w-y by omega)
    rw [Nat.cast_one,sub_self,zero_mul,add_zero] at c
    exact c.trans fl
  obtain ⟨own,safe⟩ := F.combined E M.support (window E D) g
    (fun _ gu _ gv => L.guard E M.support high gu gv) ext
  obtain ⟨sa,sb,sc⟩ := L.stocks
  refine ⟨Z,A,combine P R F.base,T,size,fun _ v => if_pos v,fun _ v => if_neg v,own,safe,?_⟩
  exact F.total (Y := R) (saved := 0) (bonus := 0) (c := 0) (l := l) (m := m) E (window E D)
    (by simpa using D.pay) (by simpa using D.stock) size
    (by simp [Nat.add_sub_of_le probe.small]) sa sb sc

end EFX.Board.Selection.Excess
