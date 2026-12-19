import EFX.LadderData

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h a p : ℝ} {X : ι → Jump.Pick} {i j d : ι}

namespace Ladder
variable (L : P.Ladder q t h X i j r a p d)


variable {b u v : ι}
def others (L : P.Ladder q t h X i j r a p d) (b : ι) :=
  L.fset.erase (if b ∈ L.fset then b else j)
def pool (L : P.Ladder q t h X i j r a p d) (b : ι) :=
  insert b (L.others b)
def active (L : P.Ladder q t h X i j r a p d) (b : ι) := L.pool b ∪ L.gset

def mix (x y : ℕ) := parcel x 0 + parcel y 1
def score (P : Board ι) (u : ι) (x y : ℕ) := (x : ℝ) + y*P.rho u
def loss (P : Board ι) (u : ι) (x y : ℕ) := (x : ℝ)-1 +
    if y = 0 then 0 else ((y : ℝ)-1)*P.rho u+P.R u

variable {x y : ℕ}
omit [DecidableEq ι] in
theorem mix_value (P : Board ι) (u : ι) (x y : ℕ) :
    value (P.v u) (mix x y) = score P u x y * P.v u 0 := by
  rw [mix,value_add,value_parcel,value_parcel,score,add_mul,mul_assoc,P.rho_mul]

omit [DecidableEq ι] in
theorem mix_erase (P : Board ι) (u : ι) (x y : ℕ) (l : Good) (hl : 0 < mix x y l) :
    value (P.v u) (erase (mix x y) l) ≤ loss P u x y * P.v u 0 := by
  have e := value_erase (P.v u) _ _ hl
  rw [mix_value,score,add_mul,mul_assoc,P.rho_mul] at e
  by_cases z : y = 0
  · subst y
    have g : l = 0 := by by_contra ne; simp [mix,parcel,Ne.symm ne] at hl
    rw [g] at e ⊢
    rw [loss,if_pos rfl]
    push_cast at *
    linarith
  rw [loss,if_neg z,add_mul,add_mul,mul_assoc,P.rho_mul,P.Rc]
  have eq : l = 0 ∨ l = 1 := by
    by_contra! bad
    simp [mix,parcel,Ne.symm bad.1,Ne.symm bad.2] at hl
  rcases eq with e'|e' <;> rw [e'] at e ⊢
  · linarith only [e,show P.v u 1 ≤ Dense.big P.v 0 1 u from le_max_right _ _]
  · linarith only [e,show P.v u 0 ≤ Dense.big P.v 0 1 u from le_max_left _ _]

omit [DecidableEq ι] in
theorem lossF (out : u ∉ P.G) (x : ℕ) (pos : 0 < y) :
    loss P u x y = (x : ℝ) + ((y : ℝ)-1)*P.rho u := by
  rw [loss,if_neg pos.ne',P.outside out]; ring

omit [DecidableEq ι] in
theorem lossG (g : u ∈ P.G) (x y : ℕ) :
    loss P u x y = (x : ℝ)-1 + y*P.rho u := by
  by_cases z : y = 0
  · simp [loss,z]
  rw [loss,if_neg z,← P.rho_in g]; ring

include L

theorem other_f (m : u ∈ L.others b) : u ∈ L.fset := (Finset.mem_erase.mp m).2
theorem other_out (m : u ∈ L.others b) : u ∉ P.G :=
  Finset.mem_compl.mp (Finset.mem_sdiff.mp (L.other_f m)).1
theorem other_ne (m : u ∈ L.others b) : u ≠ b := by
  intro e
  subst u
  have h := L.other_f m
  simp [others,h] at m

theorem pool_out (out : b ∉ P.G) (m : u ∈ L.pool b) : u ∉ P.G := by
  rcases Finset.mem_insert.mp m with e|e
  · exact e.symm ▸ out
  exact L.other_out e

theorem others_size (b : ι) : (L.others b).card = L.fset.card - 1 := by
  unfold others
  rw [Finset.card_erase_of_mem]
  split
  · assumption
  exact L.nonempty

theorem apart (out : b ∉ P.G) : Disjoint (L.pool b) L.gset :=
  Finset.disjoint_left.mpr fun _ f g => L.pool_out out f (Finset.mem_sdiff.mp g).1

theorem pool_card (b : ι) : (L.pool b).card = L.fset.card := by
  have ne : b ∉ L.others b := fun h => L.other_ne h rfl
  rw [pool,Finset.card_insert_of_notMem ne,L.others_size]
  have := L.cardpos
  omega

theorem inactive (m : u ∉ L.active b) : P.K u = h + L.net u := by
  by_cases c : X u = none
  · exact L.title c
  have w : u ∉ L.gset := fun e => m (Finset.mem_union_right _ e)
  have v : u ∉ L.others b :=
    fun e => m (Finset.mem_union_left _ (Finset.mem_insert_of_mem e))
  have out : u ∉ P.G := fun e => w (Finset.mem_sdiff.mpr ⟨e,by simpa using c⟩)
  have f : u ∈ L.fset := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr out,by simpa using c⟩
  by_cases z : b ∈ L.fset
  · have ub : u ≠ b := by intro e; subst u; simp [active,pool] at m
    exact (v (by simp [others,z,ub,f])).elim
  have eq : u = j := by by_contra e; exact v (by simp [others,z,e,f])
  rw [eq]; exact L.pivot

theorem title_count (out : b ∉ P.G) : (L.active b)ᶜ.card = P.s 2 := by
  have c := P.partition (owners X)
  have w := (c_count X).symm.trans L.copies
  rw [Finset.card_compl,active,Finset.card_union_of_disjoint (L.apart out),L.pool_card,fset,gset]
  omega

theorem countB_sum : (∑ k ∈ L.gset, L.countB k) + r = P.s 1 := by
  have e : (∑ k ∈ L.gset, Dense.flag (uppers X) k) = (uppers X).card := by
    rw [← Dense.sum_flag]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hn
    exact if_neg (fun m => hn (L.toEvent.book.hit.extra m))
  simp only [countB,Finset.sum_add_distrib,e,Finset.sum_const,smul_eq_mul]
  rw [Nat.mul_comm,gset,L.stock]

theorem g_count {l : ι} (_m : l ∈ L.gset) :
    0 < L.countB l ∧ L.countB l ≤ q+1 := by
  have := Dense.flag_le (uppers X) l
  have := L.toEvent.book.depth
  unfold countB
  omega

theorem g_lower (l : ι) : (q : ℝ)-a ≤ L.charge l := by
  unfold charge
  split
  · exact le_rfl
  linarith only [L.premium,L.disc]

theorem g_normal (m : v ∈ L.gset) (u : ι) (z : ℕ) :
    loss P u z (L.countB v) ≤ L.charge v + z - 1 + L.net u := by
  rw [loss,if_neg (L.g_count m).1.ne']
  have ne : X v ≠ none := fun e => (Finset.mem_sdiff.mp m).2 ((mem_owners X v).mpr e)
  obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp ne
  cases k
  · simp [countB,Dense.flag,hk,charge]
    by_cases g : u ∈ P.G
    · rw [← P.rho_in g]; linarith only [L.paidG g]
    rw [P.outside g]; linarith only [L.lowerF g]
  simp [countB,Dense.flag,hk,charge]
  have s : P.surplus q t h u ≤ L.net u := by
    apply le_add_of_nonneg_right
    split
    · exact L.disc
    exact le_rfl
  have e := mul_le_mul_of_nonneg_left (P.rho_le u) (Nat.cast_nonneg q (α := ℝ))
  linarith only [e,P.surplusU q t h u,s]


end Ladder
end EFX.Board
