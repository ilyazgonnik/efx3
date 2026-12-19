import EFX.BridgeCore

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

structure Seed (N : Finset ι) (d : ι) (T A : ℕ) (x : ι → ℕ) : Prop where
  amount : ∑ i ∈ N, x i = A
  high : ∀ i ∈ N, x i ≤ T+1
  low : ∀ i ∈ N, i ≠ d → T ≤ x i
  uniform : (∀ i ∈ N, x i ≤ T) ∨ ∀ i ∈ N, T ≤ x i

omit [Fintype ι] in
theorem choose_seed {T A : ℕ} (mem : d ∈ N)
    (a : T*(N.card-1) ≤ A) (b : A ≤ (T+1)*N.card) :
    ∃ x, Seed N d T A x := by
  have pos : 0 < N.card := Finset.card_pos.mpr ⟨d,mem⟩
  by_cases l : A ≤ T*N.card
  · let w := A - T*(N.card-1)
    have le : w ≤ T := by
      have eq : T*(N.card-1)+T=T*N.card := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
      unfold w; omega
    let x := fun i => if i = d then w else T
    have hi (i : ι) : x i ≤ T := by unfold x; split <;> omega
    refine ⟨x,?_,fun i _ => (hi i).trans (Nat.le_succ _),?_,Or.inl (fun i _ => hi i)⟩
    · rw [← Finset.sum_erase_add _ _ mem]
      have eq : ∑ i ∈ N.erase d, x i = ∑ _ ∈ N.erase d, T := by
        apply Finset.sum_congr rfl
        exact fun _ h => if_neg (Finset.mem_erase.mp h).1
      rw [eq,Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem mem,Nat.mul_comm,
        show x d = w by simp [x]]
      unfold w; omega
    · intro i _ ne; simp [x,ne]
  have le : A-T*N.card ≤ N.card := by rw [Nat.succ_mul] at b; omega
  obtain ⟨F,_,sub,hF⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) le
  let x := fun i => T + flag F i
  have low (i : ι) (_ : i ∈ N) : T ≤ x i := Nat.le_add_right _ _
  refine ⟨x,?_,fun i _ => Nat.add_le_add_left (flag_le _ _) _,fun i h _ => low i h,Or.inr low⟩
  have eq : ∑ i ∈ N, flag F i = F.card := by
    rw [← Finset.sum_subset sub (f := flag F) (by intro i _ hi; simp [flag,hi])]
    simp [flag]
  unfold x
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm,eq,hF]
  omega

omit [Fintype ι] in
theorem flag_sum (h : N ⊆ M) : ∑ i ∈ M, flag N i = N.card := by
  rw [← Finset.sum_subset h (f := flag N) (by intro i _ hi; simp [flag,hi])]
  simp [flag]

theorem split (P : Board ι) (W : Finset ι) :
    Wᶜ = (P.Gᶜ \ W) ∪ (P.G \ W) := by
  ext i
  by_cases g : i ∈ P.G <;> simp [g]

theorem separated (P : Board ι) (W : Finset ι) :
    Disjoint (P.Gᶜ \ W) (P.G \ W) :=
  Finset.disjoint_left.mpr (fun _ n m => Finset.mem_compl.mp (Finset.mem_sdiff.mp n).1
    (Finset.mem_sdiff.mp m).1)

end EFX.Board.Bridge
