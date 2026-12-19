import EFX.SecondReadyData
import EFX.LongGraph

noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {D : Layout ι} {T : Finset ι} {Y Z : Allocation ι}

def filled (P : Board ι) (Y : Allocation ι) := P.Gᶜ.filter fun u => 0 < Y u 1 ∨ 0 < Y u 2
def holding (P : Board ι) (Y : Allocation ι) := P.Gᶜ.filter fun u => 0 < Y u 1

theorem weight_bound (cnt : P.Gᶜ.card*(P.Gᶜ.card+1) + m ≤ ∑ u ∈ P.Gᶜ, weight P (Y u)) :
    m ≤ (filled P Y).card ∧ ∀ u ∉ P.G, Y u 2 ≠ 0 → Y u 0 = 0 := by
  let A := P.Gᶜ.filter fun u => Y u 0 = 0 ∨ Y u 2 = 0
  have eq : (∑ u ∈ P.Gᶜ, weight P (Y u)) = A.card*(P.Gᶜ.card+1) + (filled P Y).card := by
    simp only [weight,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one]
    rfl
  rw [eq] at cnt
  have sub : A ⊆ P.Gᶜ := Finset.filter_subset _ _
  have sz : P.Gᶜ.card ≤ A.card := by
    by_contra! less
    have lt := Nat.mul_le_mul_right (P.Gᶜ.card+1) (Nat.succ_le_of_lt less)
    rw [Nat.succ_mul] at lt
    have bd : (filled P Y).card ≤ P.Gᶜ.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have all := Finset.eq_of_subset_of_card_le sub sz
  rw [all] at cnt
  refine ⟨by omega,?_⟩
  intro u f c
  have b : u ∈ A := all.symm ▸ (Finset.mem_compl.mpr f)
  exact (Finset.mem_filter.mp b).2.resolve_right c

theorem Final.weights (H : Final P D q t h d k n T Y) (Q : State P D k n Y) :
    (P.G \ T).card+1 ≤ (filled P Y).card ∧ ∀ u ∉ P.G, Y u 2 ≠ 0 → Y u 0 = 0 := by
  apply weight_bound
  have cap := H.many.trans Q.count
  rw [Flow.Sum,H.weight_eq,add_assoc] at cap
  exact cap

theorem Final.clean (H : Final P D q t h d k n T Y) (Q : State P D k n Y) :
    ∀ u ∉ P.G, Y u 2 ≠ 0 → Y u 0 = 0 := (H.weights Q).2

theorem Final.title (H : Final P D q t h d k n T Y) (Q : State P D k n Y)
    (pay : Pay P k Y) (f : u ∉ P.G) (c : 0 < Y u 2) : Y u = cb k := by
  rcases Q.active u f with ord|⟨x,y,b,eq⟩
  · exact (c.ne' (H.shape n Q.cap _ ord).1).elim
  have z := H.clean Q u f c.ne'
  rw [eq,Excess.pair,BidFirst.labels.fst] at z
  subst x
  have lo := pay u f
  rw [eq,Flow.pair_bill,Nat.cast_zero,zero_add] at lo
  have le : k ≤ y := by
    exact_mod_cast (le_of_mul_le_mul_right
      (show (k : ℝ)*P.rho u ≤ y*P.rho u by linarith only [lo]) (P.rho_pos u))
  have e : y = k := by omega
  rw [eq,e]
  rfl

/-- Once the C positions on F are advanced, all remaining moves concern
ordinary positions. The integer b counts the additional ordinary moves. -/
structure Pool (P : Board ι) (D : Layout ι) (k b m : ℕ) (Z : Allocation ι) : Prop where
  time : Time P D k b
  safe : ∀ u ∉ P.G, ∀ v ∉ P.G, Safe P u (BidFirst.bill P u (Z u)) (Z v)
  outside : ∀ u ∈ P.G, ∀ v ∉ P.G, Safe P u (BidFirst.bill P u (D.base k u)) (Z v)
  paid : ∀ u ∉ P.G, D.floor u ≤ BidFirst.bill P u (Z u)
  pay : Pay P k Z
  shape : ∀ v ∉ P.G, D.shape b (Z v) ∨ Z v = cb (k+1)
  count : m+1 ≤ (holding P Z).card

theorem Final.begin (H : Final P D q t h d k n T Y) (L : Rules P D)
    (Q : State P D k n Y) (lt : n < D.fuel) (paid : Pay P k Y) :
    Pool P D k n (P.G \ T).card (addB Y (titles P Y)) := by
  have same (u) (_f : u ∉ P.G) (v) (nv : v ∉ P.G) :
      Safe P u (BidFirst.bill P u (Y u)) (addB Y (titles P Y) v) := by
    rw [addB]
    split
    · rename_i j
      rw [H.title Q paid nv (Finset.mem_filter.mp j).2]
      exact Q.title L lt paid u
    exact (Q.safe u v).resolve_right fun e => nv e.1
  refine ⟨Q.toTime,fun u f v nv => (same u f v nv).mono (step_bill _ _ _),?_,
    fun u f => (Q.paid u f).trans (step_bill _ _ _),
    fun u f => (paid u f).trans (step_bill _ _ _),?_,?_⟩
  · intro u g v nv
    rw [← Q.exactG _ g,addB]
    split
    · rename_i j
      rw [H.title Q paid nv (Finset.mem_filter.mp j).2]
      exact Q.title L lt paid u
    exact (Q.safe u v).resolve_right fun e => nv e.1
  · intro v nv
    rw [addB]
    split
    · rename_i j
      right
      rw [H.title Q paid nv (Finset.mem_filter.mp j).2,cb_step]
    rename_i no
    left
    rcases Q.active v nv with a|⟨x,y,_,e⟩
    · exact a
    exact (no (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr nv, by
      simp [e,Excess.pair,BidFirst.labels.thd]⟩)).elim
  apply (H.weights Q).1.trans
  apply Finset.card_le_card
  intro v mem
  obtain ⟨f,step⟩ := Finset.mem_filter.mp mem
  refine Finset.mem_filter.mpr ⟨f,?_⟩
  by_cases title : v ∈ titles P Y
  · simp [addB,title,single]
  rw [addB,if_neg title]
  exact step.resolve_right fun c => title (Finset.mem_filter.mpr ⟨f,c⟩)

end EFX.Board.Selection.Last
