import EFX.Coordinates
import EFX.RolesReal
import EFX.Selection

/-!
The common-order construction is invariant under a permutation of good types.
In particular, a common least favorite item suffices for all three supplies.
-/
namespace EFX
variable {ι : Type} {v : Values ι} {s : Bundle} {a b c : Good}

/-- Read the ordered coordinates 0, 1, 2 as the original types a, b, c. -/
def labels (a b c p : Good) : Good := if p = 0 then a else if p = 1 then b else c

@[simp] theorem labels_zero (a b c : Good) : labels a b c 0 = a := rfl
@[simp] theorem labels_one (a b c : Good) : labels a b c 1 = b := rfl
@[simp] theorem labels_two (a b c : Good) : labels a b c 2 = c := rfl

def relabel (a b c : Good) (x : Bundle) : Bundle :=
  triple a b c (x 0) (x 1) (x 2)

theorem Names.relabel_get (n : Names a b c) (x : Bundle) (p : Good) :
    relabel a b c x (labels a b c p) = x p := by
  have all : ∀ q : Good, q = 0 ∨ q = 1 ∨ q = 2 := by decide
  rcases all p with rfl | rfl | rfl
  · exact n.fst _ _ _
  · exact n.snd _ _ _
  · exact n.thd _ _ _

theorem Names.relabel_value (n : Names a b c) (w : Row) (x : Bundle) :
    value w (relabel a b c x) = value (w ∘ labels a b c) x := by
  have base : Names 0 1 2 := names_of_distinct (by decide) (by decide) (by decide)
  rw [n.utility,base.utility (w ∘ labels a b c) x]
  simp only [relabel,n.fst,n.snd,n.thd,Function.comp_apply,labels_zero,labels_one,labels_two]

theorem Names.labels_surjective (n : Names a b c) : Function.Surjective (labels a b c) := by
  intro p
  rcases n.cover p with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

variable [Fintype ι]

/-- Transport a solved profile from the ordered coordinates to the given names. -/
theorem Names.relabel_solution (n : Names a b c)
    (h : Solvable (fun i => v i ∘ labels a b c) (s ∘ labels a b c)) : Solvable v s := by
  obtain ⟨X,hc,hf⟩ := h
  refine ⟨fun i => relabel a b c (X i),?_,(fair_iff _ _).mpr ?_⟩
  · unfold Complete
    funext p
    obtain ⟨q,rfl⟩ := n.labels_surjective p
    simp only [supply,n.relabel_get]
    exact congrFun (show supply X = s ∘ labels a b c from hc) q
  · intro i j p hp
    obtain ⟨q,rfl⟩ := n.labels_surjective p
    rw [n.relabel_get] at hp
    rw [n.relabel_value,n.relabel_value]
    exact (fair_iff _ _).mp hf i j q hp

/-- Common B-over-A order for an arbitrary naming of all three goods. -/
theorem common_order_named (n : Names a b c) (hv : Nonnegative v)
    (hk : 0 < s c) (hm : s c < Fintype.card ι) (hr : ∀ i, v i a ≤ v i b)
    (strong : s c ≤ (Finset.univ.filter fun i => v i b ≤ v i c).card) :
    Solvable v s := by
  apply n.relabel_solution
  exact common_order_real (fun i p => hv i _) hk hm hr strong


/-- A shortage of selected favorites gives both the population bound
and the count of rows needed in the common-order theorem. -/
theorem common_order_scarce {t : ι → Good} (n : Names a b c) (hv : Nonnegative v)
    (hk : 0 < s c) (hr : ∀ i, v i a ≤ v i b)
    (ht : Favorite v t) (short : s c < fans t c) : Solvable v s := by
  rw [fans_card] at short
  have hm : s c < Fintype.card ι :=
    lt_of_lt_of_le short (Finset.card_filter_le _ _)
  apply common_order_named n hv hk hm hr
  apply le_trans short.le
  apply Finset.card_le_card
  intro i hi
  obtain ⟨mem,e⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨mem,by simpa [e] using ht i b⟩

variable [Nonempty ι]

private theorem common_minimum_pos (n : Names a b c) (hv : Positive v)
    (ha : ∀ i p, v i a ≤ v i p) : Solvable v s := by
  let t : ι → Good := fun i => if v i b ≤ v i c then c else b
  have ht : Favorite v t := by
    intro i p
    rcases n.cover p with e | e | e
    · subst p; exact ha i _
    · subst p
      by_cases h : v i b ≤ v i c <;> simp [t,h]
    · subst p
      by_cases h : v i b ≤ v i c
      · simp [t,h]
      · simp [t,h,le_of_not_ge h]
  have nv := positive_nonnegative hv
  refine reduce_layers nv ht (fun _ => True) (fun _ _ _ => trivial) ?_ s trivial
  intro r _ short
  by_cases few : FewTypes r
  · exact few_types hv few
  have pos (p : Good) : 0 < r p := Nat.pos_of_ne_zero (fun e => few ⟨p,e⟩)
  obtain ⟨p,hp⟩ := short
  rcases n.cover p with e | e | e
  · subst p
    have none (i : ι) : t i ≠ a := by
      unfold t
      split
      · exact n.ac.symm
      · exact n.ab.symm
    simp [fans_card,none] at hp
  · subst p
    have swap := names_of_distinct n.ac n.ab n.bc.symm
    exact common_order_scarce swap nv (pos b) (fun i => ha i c) ht hp
  · subst p
    exact common_order_scarce n nv (pos c) (fun i => ha i b) ht hp

/-- A common least favorite type suffices for arbitrary supplies.
Agents may disagree on the order of both other goods. -/
theorem common_minimum (a : Good) (hv : Nonnegative v) (ha : ∀ i p, v i a ≤ v i p) :
    Solvable v s := by
  have other : ∀ a : Good, ∃ b c : Good, a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide
  obtain ⟨b,c,ab,ac,bc⟩ := other a
  apply closed_solution
  intro e pos
  apply common_minimum_pos (names_of_distinct ab ac bc)
  · exact fun i p => add_pos_of_nonneg_of_pos (hv i p) pos
  · exact fun i p => add_le_add (ha i p) le_rfl

end EFX

