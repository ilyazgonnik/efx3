import EFX.LongData

/-! Reassignment inside F and simultaneous unit increments. -/
noncomputable section
namespace EFX.Board.Selection.Flow
open BidFirst BidFirst.Shifted Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {k n e z p x y w q : ℕ} {u v b : ι} {X Y : Allocation ι}


variable {D : Layout ι} {S : Finset ι}

def addB (Y : Allocation ι) (S : Finset ι) (u : ι) :=
  if u ∈ S then Y u + single 1 else Y u

theorem step_stock (Y : Allocation ι) (S : Finset ι) :
    supply (addB Y S) = supply Y + parcel S.card 1 := by
  funext p
  have eq (u : ι) : addB Y S u p = Y u p + flag S u * single 1 p := by
    by_cases m : u ∈ S <;> simp [addB,m,flag]
  simp only [supply,eq,Finset.sum_add_distrib,← Finset.sum_mul,sum_flag,Pi.add_apply]
  by_cases eq : (1 : Good) = p <;> simp [single,parcel,eq]

theorem step_bill (Y : Allocation ι) (S : Finset ι) (u : ι) :
    BidFirst.bill P u (Y u) ≤ BidFirst.bill P u (addB Y S u) := by
  by_cases m : u ∈ S
  · rw [addB,if_pos m,plus_b]
    exact le_add_of_nonneg_right (P.rho_pos _).le
  rw [addB,if_neg m]

theorem step_sum (L : Rules P D) (Y : Allocation ι) (S : Finset ι) :
    Sum P D Y ≤ Sum P D (addB Y S) := by
  apply Finset.sum_le_sum
  intro u _
  by_cases p : u ∈ S
  · rw [addB,if_pos p]
    exact L.grow _
  rw [addB,if_neg p]

theorem State.shuffle (Q : State P D k n Y) (π : Equiv.Perm ι)
    (fix : ∀ u ∉ P.Gᶜ, π u = u)
    (up : ∀ u, BidFirst.bill P u (Y u) ≤ BidFirst.bill P u (Y (π u))) :
    State P D k n (Y ∘ π) := by
  have fixed (u : ι) (g : u ∈ P.G) : π u = u := fix u (by simp [g])
  have mem (u : ι) (f : u ∉ P.G) : π u ∉ P.G := by
    intro g
    have e := π.injective (fixed _ g)
    exact f (e ▸ g)
  refine ⟨Q.toTime,?_,?_,fun u f => Q.active _ (mem _ f),
    fun u f => (Q.paid u f).trans (up u),?_⟩
  · intro u v
    by_cases g : v ∈ P.G
    · rw [show (Y ∘ π) v = Y v by simp [fixed v g]]
      exact (Q.safe u v).mono (up u)
    rcases Q.safe u (π v) with s|s
    · exact Or.inl (s.mono (up u))
    exact (mem v g s.1).elim
  · intro u g
    rw [Function.comp_apply,fixed u g,Q.exactG u g]
  have eq : ∑ u, D.weight (Y (π u)) = ∑ u, D.weight (Y u) := Equiv.sum_comp π (fun u => D.weight (Y u))
  rw [← Finset.sum_add_sum_compl P.G,← Finset.sum_add_sum_compl P.G (fun i => D.weight (Y i))] at eq
  have same : (∑ u ∈ P.G, D.weight (Y (π u))) = ∑ u ∈ P.G, D.weight (Y u) :=
    Finset.sum_congr rfl (fun u g => by rw [fixed u g])
  rw [same] at eq
  exact Q.count.trans_eq (Nat.add_left_cancel eq.symm)

theorem State.source (L : Rules P D) (Q : State P D k n Y) :
    ∃ W, State P D k n W ∧ supply W = supply Y ∧
      ∃ b ∉ P.G, ∀ u ∉ P.G, BidFirst.bill P u (W b) ≤ BidFirst.bill P u (W u) := by
  obtain ⟨π,fix,up,b,hb,ok⟩ := BidFirst.source P.Gᶜ L.live (fun u v => BidFirst.bill P u (Y v))
  refine ⟨_,Q.shuffle π fix up,?_,b,Finset.mem_compl.mp hb,
    fun u f => ok u (Finset.mem_compl.mpr f)⟩
  funext p
  exact Equiv.sum_comp π (fun u => Y u p)

omit [DecidableEq ι] in
theorem Time.mono {m : ℕ} (T : Time P D k n) (le : n ≤ m) (cap : m ≤ D.fuel) :
    Time P D k m := ⟨T.low,T.spent.trans le,cap⟩

theorem State.give (L : Rules P D) (Q : State P D k n Y)
    (p : ℕ) (cap : n+S.card ≤ D.fuel) (low : D.initial ≤ p)
    (spent : (p-D.initial)*P.G.card ≤ n+S.card)
    (protect : ∀ u v, v ∈ S → Covered P D.layers u v (BidFirst.bill P u (addB Y S u))
      (Y v + single 1))
    (g : ∀ u ∈ P.G, addB Y S u = D.base p u)
    (f : ∀ u ∉ P.G, Both D p (n+S.card) (addB Y S u)) :
    State P D p (n+S.card) (addB Y S) := by
  refine ⟨⟨low,spent,cap⟩,?_,g,f,fun u h => (Q.paid u h).trans (step_bill Y S u),
    Q.count.trans (step_sum L Y S)⟩
  intro u v
  by_cases m : v ∈ S
  · rw [show addB Y S v = Y v + single 1 by simp [addB,m]]
    exact protect u v m
  rw [show addB Y S v = Y v by simp [addB,m]]
  exact (Q.safe u v).mono (step_bill Y S u)

end EFX.Board.Selection.Flow

