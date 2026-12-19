import EFX.BidFirstSource

/-! Choose the final part of a topological order without constructing one.
Repeatedly set aside a source. The remaining agents continue to cover every
earlier source because the intermediate permutations only improve utilities. -/
noncomputable section
namespace EFX.Board.Selection.Last
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sinks (U : Finset ι) (v : ι → ι → ℝ) (n : ℕ) (enough : n ≤ U.card) :
    ∃ (π : Equiv.Perm ι) (T : Finset ι), (∀ u ∉ U, π u = u) ∧ (∀ u, v u u ≤ v u (π u)) ∧
      T ⊆ U ∧ T.card = n ∧ ∀ u ∈ T, ∀ b ∈ U, b ∉ T → v u (π b) ≤ v u (π u) := by
  induction U using Finset.strongInductionOn generalizing v with
  | _ U ih =>
    rcases enough.eq_or_lt with eq|lt
    · exact ⟨Equiv.refl _,U,fun _ _ => rfl,fun _ => le_rfl,Finset.Subset.refl _,eq.symm,
        fun _ _ _ b no => (no b).elim⟩
    have ne := Finset.card_pos.mp (Nat.zero_lt_of_lt lt)
    obtain ⟨π,fix,up,b,hb,ok⟩ := BidFirst.source U ne v
    have small : n ≤ (U.erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨τ,T,off,rise,sub,size,bound⟩ := ih (U.erase b)
      (Finset.erase_ssubset hb) (fun u j => v u (π j)) small
    refine ⟨τ.trans π,T,?_,fun u => (up u).trans (rise u),
      sub.trans (Finset.erase_subset _ _),size,?_⟩
    · intro u no
      change π (τ u) = u
      rw [off u (fun h => no (Finset.mem_erase.mp h).2),fix u no]
    intro u hu j hj nj
    change v u (π (τ j)) ≤ v u (π (τ u))
    by_cases eq : j = b
    · rw [eq,off b (Finset.notMem_erase _ _)]
      exact (ok u (Finset.mem_erase.mp (sub hu)).2).trans (rise u)
    exact bound u hu j (Finset.mem_erase.mpr ⟨eq,hj⟩) nj

end EFX.Board.Selection.Last
