import EFX.SecondReadyPool

noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {D : Layout ι} {T : Finset ι} {Y Z : Allocation ι}

variable {π : Equiv.Perm ι}

theorem fixedF (fix : ∀ u ∉ P.Gᶜ, π u = u) (g : u ∈ P.G) : π u = u := fix u (by simp [g])

theorem imageF (fix : ∀ u ∉ P.Gᶜ, π u = u) (f : u ∉ P.G) : π u ∉ P.G := by
  intro g
  have e := π.injective (fixedF fix g)
  exact f (e ▸ g)

omit [DecidableEq ι] in
theorem swap_supply (π : Equiv.Perm ι) (Z : Allocation ι) :
    supply (Z ∘ π) = supply Z := by
  funext g
  exact Equiv.sum_comp π (fun u => Z u g)

theorem hold_count (P : Board ι) (Z : Allocation ι) :
    (holding P Z).card = ∑ u ∈ P.Gᶜ, if 0 < Z u 1 then 1 else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem same_count (Z : Allocation ι) (fix : ∀ u ∉ P.Gᶜ, π u = u) :
    (holding P (Z ∘ π)).card = (holding P Z).card := by
  have e := Equiv.sum_comp π (fun u => if 0 < Z u 1 then 1 else (0 : ℕ))
  rw [← Finset.sum_add_sum_compl P.G,← Finset.sum_add_sum_compl P.G
    (fun u => if 0 < Z u 1 then 1 else (0 : ℕ))] at e
  have same : (∑ u ∈ P.G, if 0 < Z (π u) 1 then 1 else (0 : ℕ)) =
      ∑ u ∈ P.G, if 0 < Z u 1 then 1 else (0 : ℕ) :=
    Finset.sum_congr rfl fun u g => by rw [fixedF fix g]
  rw [same] at e
  rw [hold_count,hold_count]
  exact Nat.add_left_cancel e

namespace Pool
variable (R : Pool P D k b m Z)
include R

theorem shuffle (fix : ∀ u ∉ P.Gᶜ, π u = u)
    (up : ∀ u, BidFirst.bill P u (Z u) ≤ BidFirst.bill P u (Z (π u))) :
    Pool P D k b m (Z ∘ π) := by
  refine ⟨R.time,fun u f v nv => (R.safe u f _ (imageF fix nv)).mono (up u),
    fun u g v nv => R.outside u g _ (imageF fix nv),fun u f => (R.paid u f).trans (up u),
    fun u f => (R.pay u f).trans (up u),fun v nv => R.shape _ (imageF fix nv),?_⟩
  rw [same_count Z fix]
  exact R.count

theorem give (L : Rules P D) (lt : b < D.fuel) (fail : ¬Pay P (k+1) Z)
    (f : v ∉ P.G) (old : ∀ u ∉ P.G, BidFirst.bill P u (Z v) ≤ BidFirst.bill P u (Z u)) :
    Pool P D k (b+1) m (addB Z {v}) := by
  have reg : D.shape b (Z v) := by
    rcases R.shape v f with mem|c
    · exact mem
    apply (fail _).elim
    intro u fu
    have cmp := old u fu
    rw [c,cb_bill] at cmp
    linarith only [cmp]
  obtain ⟨zero,new,side⟩ := L.ordinary k b R.time lt _ reg
  refine ⟨R.time.mono (Nat.le_succ b) lt,?_,?_,
    fun u nf => (R.paid u nf).trans (step_bill _ _ _),
    fun u nf => (R.pay u nf).trans (step_bill _ _ _),?_,?_⟩
  · intro u nf j nj
    apply Safe.mono _ (step_bill _ _ _)
    by_cases e : j = v
    · subst j
      rw [addB,if_pos (Finset.mem_singleton_self _),Safe,plus_b]
      refine ⟨add_le_add (old u nf) (P.rho_le u),?_⟩
      intro p pos
      rcases BidFirst.labels.cover p with rfl|rfl|rfl
      · simp only [row,if_true]
        exact add_le_add (old u nf) (rhoF nf)
      · simp only [row,if_true,if_false,show (1 : Good) ≠ 0 by decide]
        exact add_le_add (old u nf) le_rfl
      simp [zero,single] at pos
    rw [addB,if_neg (by simp [e])]
    exact R.safe u nf j nj
  · intro u g j nj
    by_cases e : j = v
    · subst j
      rw [addB,if_pos (Finset.mem_singleton_self _)]
      exact side u g
    rw [addB,if_neg (by simp [e])]
    exact R.outside u g j nj
  · intro j nj
    by_cases e : j = v
    · subst j
      rw [addB,if_pos (Finset.mem_singleton_self _)]
      exact Or.inl new
    rw [addB,if_neg (by simp [e])]
    exact (R.shape j nj).imp_left (L.persist b (b+1) (Nat.le_succ b) _)
  apply R.count.trans
  apply Finset.card_le_card
  intro j jh
  obtain ⟨jg,jb⟩ := Finset.mem_filter.mp jh
  exact Finset.mem_filter.mpr ⟨jg,by unfold addB; split <;> simp [single,jb]⟩

theorem walk (L : Rules P D) (n : ℕ) (cap : b+n ≤ D.fuel) :
    ∃ e W, e ≤ n ∧ Pool P D k (b+e) m W ∧ supply W = supply Z + parcel e 1 ∧
      (∀ u ∈ P.G, W u = Z u) ∧ (e = n ∨ Pay P (k+1) W) := by
  induction n generalizing Z b with
  | zero => exact ⟨0,Z,le_rfl,R,by simp,fun _ _ => rfl,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨π,fix,up,v,vmem,old⟩ := BidFirst.source P.Gᶜ L.live
      (fun u j => BidFirst.bill P u (Z j))
    have f := Finset.mem_compl.mp vmem
    have r := R.shuffle fix up
    have off (u) (g : u ∈ P.G) : (Z ∘ π) u = Z u := by rw [Function.comp_apply,fixedF fix g]
    by_cases pay : Pay P (k+1) (Z ∘ π)
    · exact ⟨0,_,Nat.zero_le _,r,by simp [swap_supply],off,Or.inr pay⟩
    have r1 := r.give L (by omega) pay f (fun u nf => old u (Finset.mem_compl.mpr nf))
    obtain ⟨e,W,le,s,stock,out,endp⟩ := ih r1 (by omega)
    refine ⟨e+1,W,by omega,?_,?_,?_,endp.imp_left (by omega)⟩
    · rwa [show b+(e+1)=b+1+e by omega]
    · rw [stock,step_stock,Finset.card_singleton,swap_supply,parcel_succ e 1,
        parcel_succ 0 1,parcel_zero,zero_add]
      ac_rfl
    intro u g
    have ne : u ≠ v := fun e => f (e ▸ g)
    rw [out u g,addB,if_neg (by simp [ne]),off _ g]

end Pool
end EFX.Board.Selection.Last
