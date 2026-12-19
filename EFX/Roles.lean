import Std

/-!
Four roles in the transfer between two neighboring balanced assignments.
The role table is O₀, O₁, Z₀, Z₁ in the accompanying mathematical proof.
O denotes ordinary, Z denotes one C. The index records an extra B.
-/
namespace EFX.Roles

inductive Role where
  | o0 | o1 | z0 | z1
  deriving DecidableEq, Repr

open Role

abbrev Flow := Role → Role → Nat

/-- At each checkpoint one upper ordinary becomes lower and one lower C
position becomes upper. Only movements between distinct roles are counted. -/
structure Balance (F : Flow) : Prop where
  ordinary0 : F o0 o1 + F o0 z0 + F o0 z1 + 1 = F o1 o0 + F z0 o0 + F z1 o0
  ordinary1 : F o1 o0 + F o1 z0 + F o1 z1 = F o0 o1 + F z0 o1 + F z1 o1 + 1
  withC0 : F z0 o0 + F z0 o1 + F z0 z1 = F o0 z0 + F o1 z0 + F z1 z0 + 1
  withC1 : F z1 o0 + F z1 o1 + F z1 z0 + 1 = F o0 z1 + F o1 z1 + F z0 z1

/-- In a loop-free graph on four roles these are all possible lengths
of a simple directed cycle. -/
structure Acyclic (F : Flow) : Prop where
  pair : ∀ a b, 0 < F a b → F b a = 0
  triple : ∀ a b c, 0 < F a b → 0 < F b c → F c a = 0
  quad : ∀ a b c d, 0 < F a b → 0 < F b c → 0 < F c d → F d a = 0

theorem acyclic_of_rank {F : Flow} (r : Role → Int)
    (inc : ∀ x y, 0 < F x y → r x < r y) : Acyclic F := by
  constructor
  · intro a b e
    have h := inc a b e
    have h' := inc b a
    omega
  · intro a b c e f
    have h := inc a b e
    have k := inc b c f
    have l := inc c a
    omega
  · intro a b c d e f g
    have h := inc a b e
    have k := inc b c f
    have l := inc c d g
    have m := inc d a
    omega

def fromC (F : Flow) : Nat := F z0 o0 + F z0 o1 + F z1 o0 + F z1 o1

def Reversal (F : Flow) : Prop :=
  (0 < F o1 z0 ∧ 0 < F o0 z1) ∨ (0 < F z1 o0 ∧ 0 < F z0 o1)


private theorem no_back {F : Flow} (ha : Acyclic F)
    (p q a b : Role)
    (hp : F p q + F p a + F p b = F q p + F a p + F b p + 1)
    (hq : F q p + F q a + F q b = F p q + F a q + F b q + 1)
    (hw : F a p + F a q + F a b + 1 = F p a + F q a + F b a) :
    F a p = 0 := by
  by_cases e : F a p = 0
  · exact e
  have hap : 0 < F a p := by omega
  have hpa := ha.pair a p hap
  by_cases h : F q a = 0
  · have hba : 0 < F b a := by omega
    have hpb := ha.triple b a p hba hap
    have hpq : 0 < F p q := by omega
    have hqb := ha.quad b a p q hba hap hpq
    omega
  · have hqa : 0 < F q a := by omega
    have haq := ha.pair q a hqa
    have hpq := ha.triple q a p hqa hap
    have hpb : 0 < F p b := by omega
    have hba := ha.triple a p b hap hpb
    have hbq := ha.quad q a p b hqa hap hpb
    omega

/-- Two simultaneous changes from C to ordinary force a reversal
of which of two agents holds the extra B. -/
theorem double_forces_reversal {F : Flow} (hb : Balance F)
    (ha : Acyclic F) (hx : 2 ≤ fromC F) : Reversal F := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hb
  have a := no_back ha o1 z0 o0 z1 (by omega) (by omega) (by omega)
  have b := no_back ha z0 o1 o0 z1 (by omega) (by omega) (by omega)
  have c := no_back ha o1 z0 z1 o0 (by omega) (by omega) (by omega)
  have d := no_back ha z0 o1 z1 o0 (by omega) (by omega) (by omega)
  have hp := ha.pair o1 z0
  have hu := ha.pair o0 z1
  unfold fromC at hx
  unfold Reversal
  omega

section Assignment

variable {ι : Type} {xs : List ι} {A B : ι → Role}

/-- An assignment with a unique maximum total score has this property.
A competing permutation on distinct roles extends by leaving all
other agents fixed. Only this local consequence is used. -/
def StrictOpt {β : Type} (v : ι → β → Int) (A : ι → β) : Prop :=
  ∀ (agents : List ι) (alt : List β),
    (agents.map A).Nodup → (agents.map A).Perm alt → agents.map A ≠ alt →
    (agents.zipWith v alt).sum < (agents.zipWith v (agents.map A)).sum

variable {v : ι → Role → Int}

theorem exchange {β : Type} {v : ι → β → Int} {A : ι → β}
    (ha : StrictOpt v A) {i j : ι} (ne : A i ≠ A j) :
    v i (A j) + v j (A i) < v i (A i) + v j (A j) := by
  have h := ha [i,j] [A j, A i] (by simp [ne])
    (List.Perm.swap _ _ []) (by simp [ne])
  simpa using h

private theorem not_rotation (ha : StrictOpt v A) (hb : StrictOpt v B)
    (l : List ι) (nd : (l.map A).Nodup) (same : (l.map A).Perm (l.map B))
    (ne : l.map A ≠ l.map B) : False := by
  exact Int.lt_asymm (ha l _ nd same ne) (hb l _ (same.nodup nd) same.symm (Ne.symm ne))

/-- Physical movements. A row whose role is unchanged gives no edge. -/
def moves (xs : List ι) (A B : ι → Role) : Flow := fun x y =>
  xs.countP (fun i => decide (A i = x ∧ B i = y ∧ x ≠ y))

theorem edge {x y : Role} : 0 < moves xs A B x y ↔
    ∃ i, i ∈ xs ∧ A i = x ∧ B i = y ∧ x ≠ y := by
  simp [moves, List.countP_pos_iff]

private theorem no_pair (ha : StrictOpt v A) (hb : StrictOpt v B)
    (x y : Role) (h : 0 < moves xs A B x y) : moves xs A B y x = 0 := by
  obtain ⟨i,_,ai,bi,nxy⟩ := edge.mp h
  by_cases k : 0 < moves xs A B y x
  · obtain ⟨j,_,aj,bj,_⟩ := edge.mp k
    exact (not_rotation ha hb [i,j] (by simp [ai,aj,nxy])
      (by simp [ai,bi,aj,bj]; exact List.Perm.swap _ _ [])
      (by simp [ai,bi,nxy])).elim
  · omega

theorem optimal_acyclic (ha : StrictOpt v A) (hb : StrictOpt v B) :
    Acyclic (moves xs A B) := by
  refine ⟨no_pair ha hb, ?_, ?_⟩
  · intro x y z e f
    by_cases k : 0 < moves xs A B z x
    · obtain ⟨i,_,ai,bi,nxy⟩ := edge.mp e
      obtain ⟨j,_,aj,bj,nyz⟩ := edge.mp f
      obtain ⟨l,_,al,bl,nzx⟩ := edge.mp k
      exact (not_rotation ha hb [i,j,l]
        (by simp [ai,aj,al,nxy,nyz,Ne.symm nzx])
        (by simp [ai,bi,aj,bj,al,bl]
            exact List.perm_append_comm (l₁:=[x]) (l₂:=[y,z]))
        (by simp [ai,bi,nxy])).elim
    · omega
  · intro x y z w e f g
    by_cases k : 0 < moves xs A B w x
    · have nxz : x ≠ z := by
        intro ez
        subst z
        exact (Nat.ne_of_gt f) (no_pair ha hb _ _ e)
      have nyw : y ≠ w := by
        intro ew
        subst w
        exact (Nat.ne_of_gt g) (no_pair ha hb _ _ f)
      obtain ⟨i,_,ai,bi,nxy⟩ := edge.mp e
      obtain ⟨j,_,aj,bj,nyz⟩ := edge.mp f
      obtain ⟨l,_,al,bl,nzw⟩ := edge.mp g
      obtain ⟨m,_,am,bm,nwx⟩ := edge.mp k
      exact (not_rotation ha hb [i,j,l,m]
        (by simp [ai,aj,al,am,nxy,nxz,Ne.symm nwx,nyz,nyw,nzw])
        (by simp [ai,bi,aj,bj,al,bl,am,bm]
            exact List.perm_append_comm (l₁:=[x]) (l₂:=[y,z,w]))
        (by simp [ai,bi,nxy])).elim
    · omega

/-- The cumulative number occupying a given role. -/
def count (xs : List ι) (A : ι → Role) (p : Role) : Nat :=
  xs.countP fun i => decide (A i = p)

/-- The two inventory changes at adjacent balanced checkpoints. -/
structure Adjacent (xs : List ι) (A B : ι → Role) : Prop where
  ordinary0 : count xs B o0 = count xs A o0 + 1
  ordinary1 : count xs A o1 = count xs B o1 + 1
  withC0 : count xs A z0 = count xs B z0 + 1
  withC1 : count xs B z1 = count xs A z1 + 1

private theorem stationary (x : Role) : moves xs A B x x = 0 := by
  by_cases e : 0 < moves xs A B x x
  · obtain ⟨_,_,_,_,n⟩ := edge.mp e
    exact (n rfl).elim
  · omega

private def outgoing (F : Flow) (x : Role) := F x o0 + F x o1 + F x z0 + F x z1
private def incoming (F : Flow) (x : Role) := F o0 x + F o1 x + F z0 x + F z1 x

private def transfer (a b : Role) : Flow := fun x y =>
  if a = x ∧ b = y ∧ x ≠ y then 1 else 0

private def bit (a b : Role) : Nat := if a = b then 1 else 0

private theorem single_conserve (a b x : Role) :
    outgoing (transfer a b) x + bit b x =
    incoming (transfer a b) x + bit a x := by
  cases a <;> cases b <;> cases x <;> decide

private theorem moves_cons (i : ι) (x y : Role) :
    moves (i :: xs) A B x y = moves xs A B x y + transfer (A i) (B i) x y := by
  simp only [moves, List.countP_cons, decide_eq_true_eq, transfer]

private theorem count_cons (i : ι) (x : Role) :
    count (i :: xs) A x = count xs A x + bit (A i) x := by
  simp only [count, List.countP_cons, decide_eq_true_eq, bit]

private theorem conserve (xs : List ι) (A B : ι → Role) (x : Role) :
    outgoing (moves xs A B) x + count xs B x =
    incoming (moves xs A B) x + count xs A x := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h := single_conserve (A i) (B i) x
    simp only [outgoing, incoming, count_cons, moves_cons] at h ih ⊢
    omega

theorem moves_balance (h : Adjacent xs A B) : Balance (moves xs A B) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  have a := conserve xs A B o0
  have b := conserve xs A B o1
  have c := conserve xs A B z0
  have d := conserve xs A B z1
  simp only [outgoing,incoming,stationary,Nat.add_zero,Nat.zero_add] at a b c d
  constructor <;> omega

end Assignment
section Transfer

variable {ι : Type} {xs : List ι} {A B : ι → Role} {ρ D : ι → Int}

def Ordinary (x : Role) : Prop := x = o0 ∨ x = o1
def Carries (x : Role) : Prop := x = z0 ∨ x = z1

instance (x : Role) : Decidable (Ordinary x) := by unfold Ordinary; infer_instance
instance (x : Role) : Decidable (Carries x) := by unfold Carries; infer_instance

theorem split (x : Role) : Ordinary x ∨ Carries x := by cases x <;> decide

private theorem opposite {x y : Role} (h : Carries x) (k : Ordinary y) : x ≠ y := by
  rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> decide

private theorem fromC_eq (xs : List ι) (A B : ι → Role) :
    fromC (moves xs A B) = xs.countP (fun i => decide (Carries (A i) ∧ Ordinary (B i))) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have single (x y : Role) : fromC (transfer x y) =
        if Carries x ∧ Ordinary y then 1 else 0 := by
      cases x <;> cases y <;> decide
    have one := single (A i) (B i)
    simp only [fromC, moves_cons,List.countP_cons,decide_eq_true_eq] at ih one ⊢
    omega

private theorem two_count {p : ι → Bool} {i j : ι} (ne : i ≠ j)
    (hi : i ∈ xs) (hj : j ∈ xs) (pi : p i) (pj : p j) : 2 ≤ xs.countP p := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    rw [List.mem_cons] at hi hj
    rw [List.countP_cons]
    rcases hi with e | hi
    · subst a
      have h : 0 < xs.countP p := List.countP_pos_iff.mpr
        ⟨j,hj.resolve_left (Ne.symm ne),pj⟩
      simp only [pi,if_true]
      omega
    · rcases hj with e | hj
      · subst a
        have h : 0 < xs.countP p := List.countP_pos_iff.mpr ⟨i,hi,pi⟩
        simp only [pj,if_true]
        omega
      · exact Nat.le_trans (ih hi hj) (Nat.le_add_right _ _)

/-- Utilities net of the common ordinary term. For integer input,
normalizations can be cleared by a common positive denominator. -/
def score (ρ D : ι → Int) (i : ι) : Role → Int
  | o0 => 0
  | o1 => ρ i
  | z0 => D i
  | z1 => D i + ρ i

theorem no_reversal (ha : StrictOpt (score ρ D) A) (hb : StrictOpt (score ρ D) B) :
    ¬ Reversal (moves xs A B) := by
  rintro (⟨e,f⟩ | ⟨e,f⟩)
  all_goals
    obtain ⟨i,_,ai,bi,_⟩ := edge.mp e
    obtain ⟨j,_,aj,bj,_⟩ := edge.mp f
    have h := exchange ha (i:=i) (j:=j) (by simp [ai,aj])
    have k := exchange hb (i:=i) (j:=j) (by simp [bi,bj])
    simp [ai,aj,bi,bj,score] at h k
    omega

/-- Across adjacent optimal assignments at most one agent can move
from the class carrying C into the ordinary class. -/
theorem at_most_one_transfer (h : Adjacent xs A B)
    (ha : StrictOpt (score ρ D) A) (hb : StrictOpt (score ρ D) B) :
    fromC (moves xs A B) ≤ 1 := by
  have bad := no_reversal (xs:=xs) ha hb
  have force := double_forces_reversal (moves_balance h) (optimal_acyclic ha hb)
  exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun e => bad (force e)))

theorem no_simultaneous_switch (h : Adjacent xs A B)
    (ha : StrictOpt (score ρ D) A) (hb : StrictOpt (score ρ D) B)
    {i j : ι} (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j)
    (ic : Carries (A i)) (jc : Carries (A j))
    (io : Ordinary (B i)) (jo : Ordinary (B j)) : False := by
  have upper := at_most_one_transfer h ha hb
  rw [fromC_eq] at upper
  have lower := two_count (p:=fun q => decide (Carries (A q) ∧ Ordinary (B q))) ne hi hj
    (decide_eq_true (And.intro ic io)) (decide_eq_true (And.intro jc jo))
  omega

private theorem early_order (ha : StrictOpt (score ρ D) A) {i j : ι}
    (hi : Carries (A i)) (hj : Ordinary (A j))
    (bad : score ρ D i (A i) < 0) (pos : 0 < D j) (ρi : 0 ≤ ρ i) (ρj : 0 ≤ ρ j) :
    A i = z0 ∧ A j = o1 ∧ ρ i < ρ j ∧ D j < ρ j := by
  have h := exchange ha (opposite hi hj)
  rcases hi with ai | ai <;> rcases hj with aj | aj <;>
    simp [ai,aj,score] at h bad ⊢ <;> omega

private theorem late_order (hb : StrictOpt (score ρ D) B) {i j : ι}
    (hi : Carries (B i)) (hj : Ordinary (B j))
    (neg : D i < 0) (bad : score ρ D j (B j) < D j) (ρi : 0 ≤ ρ i) (ρj : 0 ≤ ρ j) :
    B i = z1 ∧ B j = o0 ∧ ρ j < ρ i ∧ 0 < ρ i + D i := by
  have h := exchange hb (opposite hi hj)
  rcases hi with bi | bi <;> rcases hj with bj | bj <;>
    simp [bi,bj,score] at h bad ⊢ <;> omega

private theorem first_switches (h : Adjacent xs A B)
    (ha : StrictOpt (score ρ D) A) (hb : StrictOpt (score ρ D) B)
    {i j : ι} (mi : i ∈ xs) (mj : j ∈ xs)
    (ic : Carries (A i)) (jo : Ordinary (B j))
    (io : Ordinary (B i)) (jo' : Ordinary (A j))
    (bad₁ : score ρ D i (A i) < 0) (bad₂ : score ρ D j (B j) < D j)
    (pos : 0 < D j) (positive : ∀ i, 0 ≤ ρ i) : False := by
  obtain ⟨ai,aj,order,limit⟩ := early_order ha ic jo' bad₁ pos (positive i) (positive j)
  have bj : B j = o0 := by
    rcases jo with bj | bj
    · exact bj
    · simp [bj,score] at bad₂
      omega
  have bi : B i = o0 := by
    rcases io with bi | bi
    · exact bi
    · have k := exchange hb (i:=i) (j:=j) (by simp [bi,bj])
      simp [bi,bj,score] at k
      omega
  have f : 0 < moves xs A B z0 o0 := edge.mpr ⟨i,mi,ai,bi,by decide⟩
  have g : 0 < moves xs A B o1 o0 := edge.mpr ⟨j,mj,aj,bj,by decide⟩
  have h₀ := (moves_balance h).ordinary0
  have ac := optimal_acyclic (xs:=xs) ha hb
  have k₁ := ac.pair _ _ f
  have k₂ := ac.pair _ _ g
  have out : 0 < moves xs A B o0 z1 := by omega
  obtain ⟨l,_,al,bl,_⟩ := edge.mp out
  have h₁ := exchange ha (i:=i) (j:=l) (by simp [ai,al])
  have h₂ := exchange ha (i:=j) (j:=l) (by simp [aj,al])
  simp [ai,aj,al,score] at h₁ h₂ bad₁
  have last := late_order hb (i:=l) (Or.inr bl) jo (by omega) bad₂ (positive l) (positive j)
  omega

private theorem second_switches (h : Adjacent xs A B)
    (ha : StrictOpt (score ρ D) A) (hb : StrictOpt (score ρ D) B)
    {i j : ι} (mi : i ∈ xs) (mj : j ∈ xs)
    (ic : Carries (A i)) (jo : Ordinary (B j))
    (ic' : Carries (B i)) (jc : Carries (A j))
    (bad₁ : score ρ D i (A i) < 0) (bad₂ : score ρ D j (B j) < D j)
    (neg : D i < 0) (positive : ∀ i, 0 ≤ ρ i) : False := by
  obtain ⟨bi,bj,order,limit⟩ := late_order hb ic' jo neg bad₂ (positive i) (positive j)
  have ai : A i = z0 := by
    rcases ic with ai | ai
    · exact ai
    · simp [ai,score] at bad₁
      omega
  have aj : A j = z0 := by
    rcases jc with aj | aj
    · exact aj
    · have k := exchange ha (i:=i) (j:=j) (by simp [ai,aj])
      simp [ai,aj,score] at k
      omega
  have f : 0 < moves xs A B z0 z1 := edge.mpr ⟨i,mi,ai,bi,by decide⟩
  have g : 0 < moves xs A B z0 o0 := edge.mpr ⟨j,mj,aj,bj,by decide⟩
  have h₀ := (moves_balance h).withC0
  have ac := optimal_acyclic (xs:=xs) ha hb
  have k₁ := ac.pair _ _ f
  have k₂ := ac.pair _ _ g
  have inc : 0 < moves xs A B o1 z0 := by omega
  obtain ⟨l,_,al,bl,_⟩ := edge.mp inc
  have h₁ := exchange hb (i:=i) (j:=l) (by simp [bi,bl])
  have h₂ := exchange hb (i:=j) (j:=l) (by simp [bj,bl])
  simp [bi,bj,bl,score] at h₁ h₂ bad₂
  have first := early_order ha (j:=l) ic (Or.inr al) bad₁ (by omega) (positive i) (positive l)
  omega

/-- An earlier C owner cannot strictly prefer the lower ordinary role
while a later ordinary owner strictly prefers the lower C role. -/
theorem no_adjacent_violations (h : Adjacent xs A B)
    (ha : StrictOpt (score ρ D) A) (hb : StrictOpt (score ρ D) B)
    (positive : ∀ i, 0 ≤ ρ i) {i j : ι} (mi : i ∈ xs) (mj : j ∈ xs)
    (ic : Carries (A i)) (jo : Ordinary (B j))
    (bad₁ : score ρ D i (A i) < 0) (bad₂ : score ρ D j (B j) < D j) : False := by
  have ri := positive i
  have rj := positive j
  have neg : D i < 0 := by
    rcases ic with ai | ai <;> simp [ai,score] at bad₁ <;> omega
  have pos : 0 < D j := by
    rcases jo with bj | bj <;> simp [bj,score] at bad₂ <;> omega
  rcases split (B i) with io | ic'
  · rcases split (A j) with jo' | jc
    · exact first_switches h ha hb mi mj ic jo io jo' bad₁ bad₂ pos positive
    · have ne : i ≠ j := by
        intro e
        subst j
        omega
      exact no_simultaneous_switch h ha hb mi mj ne ic jc io jo
  · rcases split (A j) with jo' | jc
    · have e := early_order ha ic jo' bad₁ pos ri rj
      have l := late_order hb ic' jo neg bad₂ ri rj
      omega
    · exact second_switches h ha hb mi mj ic jo ic' jc bad₁ bad₂ neg positive

end Transfer

/-- A finite interval with no ordinary failure at zero, no C failure at
the last index, and no adjacent C / ordinary failure has a safe index.
Monotonicity of the failures is unnecessary. -/
theorem discrete_crossing {endIndex : Nat} {badC badO : Nat → Prop}
    (start : ¬ badO 0) (finish : ¬ badC endIndex)
    (step : ∀ n, n < endIndex → badC n → badO (n+1) → False) :
    ∃ n, n ≤ endIndex ∧ ¬ badC n ∧ ¬ badO n := by
  by_cases h : ∃ n, n ≤ endIndex ∧ ¬ badC n ∧ ¬ badO n
  · exact h
  · have force (n : Nat) (bound : n ≤ endIndex) (ok : ¬ badO n) : badC n := by
      by_cases h' : badC n
      · exact h'
      · exact (h ⟨n,bound,h',ok⟩).elim
    have all (n : Nat) (bound : n ≤ endIndex) : badC n := by
      induction n with
      | zero => exact force 0 bound start
      | succ n ih =>
        exact force (n+1) bound (step n bound (ih (by omega)))
    exact (finish (all endIndex (by omega))).elim

/-- The roles and offsets may change with the index. The two witness
implications are exactly what is needed from the physical deletion test. -/
theorem optimal_checkpoint {ι : Type} {endIndex : Nat}
    {badC badO : Nat → Prop} {xs : List ι} {ρ : ι → Int}
    (positive : ∀ i, 0 ≤ ρ i)
    (start : ¬ badO 0) (finish : ¬ badC endIndex)
    (adj : ∀ n, n < endIndex →
      ∃ (D : ι → Int) (A B : ι → Role),
        Adjacent xs A B ∧ StrictOpt (score ρ D) A ∧ StrictOpt (score ρ D) B ∧
        (badC n → ∃ i, i ∈ xs ∧ Carries (A i) ∧ score ρ D i (A i) < 0) ∧
        (badO (n+1) → ∃ j, j ∈ xs ∧ Ordinary (B j) ∧ score ρ D j (B j) < D j)) :
    ∃ n, n ≤ endIndex ∧ ¬ badC n ∧ ¬ badO n := by
  apply discrete_crossing start finish
  intro n hn left right
  obtain ⟨D,A,B,h,ha,hb,hx,hy⟩ := adj n hn
  obtain ⟨i,mi,ic,x⟩ := hx left
  obtain ⟨j,mj,jo,y⟩ := hy right
  exact no_adjacent_violations h ha hb positive mi mj ic jo x y

/-! ## Literal B and C bundles -/

abbrev Bundle := Nat × Bool

def physical (a b : Nat) : Role → Bundle
  | o0 => (a,false)
  | o1 => (a+1,false)
  | z0 => (b,true)
  | z1 => (b+1,true)

def encode (a b : Nat) (X : Bundle) : Role :=
  if X.2 then (if X.1 = b then z0 else z1)
  else (if X.1 = a then o0 else o1)

private theorem undo (a b : Nat) (r : Role) : encode a b (physical a b r) = r := by
  cases r <;> simp [encode,physical]

section Physical

variable {ι : Type} {xs : List ι} {X : ι → Bundle} {ρ K : ι → Int}

def value (ρ K : ι → Int) (i : ι) (p : Bundle) : Int :=
  (p.1 : Int) * ρ i + if p.2 then K i else 0

def offset (ρ K : ι → Int) (a b : Nat) (i : ι) : Int :=
  (b : Int) * ρ i + K i - (a : Int) * ρ i

private theorem role_value (a b : Nat) (i : ι) (r : Role) :
    value ρ K i (physical a b r) =
      (a : Int) * ρ i + score ρ (offset ρ K a b) i r := by
  cases r <;> simp [physical,value,score,offset,Int.add_mul] <;> omega

private theorem role_sum (a b : Nat) (agents : List ι) (roles : List Role)
    (h : agents.length = roles.length) :
    (agents.zipWith (value ρ K) (roles.map (physical a b))).sum =
    (agents.map fun i => (a : Int) * ρ i).sum +
    (agents.zipWith (score ρ (offset ρ K a b)) roles).sum := by
  induction agents generalizing roles with
  | nil => cases roles <;> simp_all
  | cons i agents ih =>
    cases roles with
    | nil => simp at h
    | cons x roles =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, role_value, ih roles h]
      omega

theorem physical_opt {a b : Nat} {A : ι → Role}
    (h : StrictOpt (value ρ K) (physical a b ∘ A)) :
    StrictOpt (score ρ (offset ρ K a b)) A := by
  intro agents alt nd perm ne
  have nd' : ((agents.map A).map (physical a b)).Nodup := by
    apply List.Pairwise.map (physical a b) _ nd
    intro x y hxy e
    apply hxy
    simpa only [undo] using congrArg (encode a b) e
  have ne' : (agents.map A).map (physical a b) ≠ alt.map (physical a b) := by
    intro e
    apply ne
    have cancel (l : List Role) : (l.map (physical a b)).map (encode a b) = l := by
      induction l with
      | nil => rfl
      | cons x l ih => simp [undo,ih]
    simpa only [cancel] using congrArg (List.map (encode a b)) e
  have perm' := perm.map (physical a b)
  rw [List.map_map] at nd' ne' perm'
  have key := h agents _ nd' perm' ne'
  have len : agents.length = alt.length := by simpa using perm.length_eq
  rw [← List.map_map, role_sum a b _ alt len, role_sum a b _ _ (by simp)] at key
  omega

def people (xs : List ι) (X : ι → Bundle) (flag : Bool) :=
  xs.countP (fun i => decide ((X i).2 = flag))

def goods (xs : List ι) (X : ι → Bundle) (flag : Bool) :=
  (xs.map fun i => if (X i).2 = flag then (X i).1 else 0).sum

/-- A layer has exactly the prescribed number of agents and B copies.
Each B count differs from the group's average by strictly less than one.
The strict inequalities also cover an integral average. -/
structure Layer (xs : List ι) (X : ι → Bundle) (flag : Bool) (size total : Nat) : Prop where
  num : people xs X flag = size
  stock : goods xs X flag = total
  near : ∀ i, (X i).2 = flag →
    (X i).1 * size < total + size ∧ total < ((X i).1+1) * size

/-- Ordinary agents and C recipients split all B in two balanced layers. -/
structure Balanced (xs : List ι) (X : ι → Bundle) (m k B t : Nat) : Prop where
  ordinary : Layer xs X false m (B-t)
  withC : Layer xs X true k t

private theorem close_counts {f : Bool} {n total d : Nat} (h : Layer xs X f n total)
    (lo : d*n ≤ total) (hi : total ≤ (d+1)*n) {i : ι} (flag : (X i).2 = f) :
    d ≤ (X i).1 ∧ (X i).1 ≤ d+1 := by
  obtain ⟨p,q⟩ := h.near i flag
  constructor
  · by_cases e : d ≤ (X i).1
    · exact e
    have key := Nat.mul_le_mul_right n (show (X i).1+1 ≤ d by omega)
    omega
  · by_cases e : (X i).1 ≤ d+1
    · exact e
    have key := Nat.mul_le_mul_right n (show d+1+1 ≤ (X i).1 by omega)
    rw [Nat.succ_mul] at key
    omega

private theorem uniform_low {f : Bool} {n total d : Nat} (h : Layer xs X f n total)
    (lo : d*n ≤ total) {i : ι} (flag : (X i).2 = f) : d ≤ (X i).1 := by
  have b := (h.near i flag).2
  by_cases e : d ≤ (X i).1
  · exact e
  have key := Nat.mul_le_mul_right n (show (X i).1+1 ≤ d by omega)
  omega

private theorem uniform_high {f : Bool} {n total d : Nat} (h : Layer xs X f n total)
    (hi : total ≤ d*n) {i : ι} (flag : (X i).2 = f) : (X i).1 ≤ d := by
  have b := (h.near i flag).1
  by_cases e : (X i).1 ≤ d
  · exact e
  have key := Nat.mul_le_mul_right n (show d+1 ≤ (X i).1 by omega)
  rw [Nat.succ_mul] at key
  omega

private theorem occupation (xs : List ι) (A : ι → Role) (a b : Nat) :
    people xs (physical a b ∘ A) false = count xs A o0 + count xs A o1 ∧
    goods xs (physical a b ∘ A) false =
      a * people xs (physical a b ∘ A) false + count xs A o1 ∧
    people xs (physical a b ∘ A) true = count xs A z0 + count xs A z1 ∧
    goods xs (physical a b ∘ A) true =
      b * people xs (physical a b ∘ A) true + count xs A z1 := by
  induction xs with
  | nil => simp [people,goods,count]
  | cons i xs ih =>
    cases ai : A i <;>
      simp [people,goods,count,ai,physical,Nat.mul_add] at ih ⊢ <;> omega

private theorem representation {m k B t a b : Nat} (h : Balanced xs X m k B t)
    (ol : a*m ≤ B-t) (ou : B-t ≤ (a+1)*m)
    (cl : b*k ≤ t) (cu : t ≤ (b+1)*k) :
    ∃ A : ι → Role, X = physical a b ∘ A ∧
      m = count xs A o0 + count xs A o1 ∧ B-t = a*m + count xs A o1 ∧
      k = count xs A z0 + count xs A z1 ∧ t = b*k + count xs A z1 := by
  let A := encode a b ∘ X
  have rep : X = physical a b ∘ A := by
    funext i
    change X i = physical a b (encode a b (X i))
    cases f : (X i).2 with
    | false =>
      have bounds := close_counts h.ordinary ol ou f
      have e : (X i).1 = a ∨ (X i).1 = a+1 := by omega
      apply Prod.ext <;> rcases e with eq | eq <;> simp [encode,f,eq,physical]
    | true =>
      have bounds := close_counts h.withC cl cu f
      have e : (X i).1 = b ∨ (X i).1 = b+1 := by omega
      apply Prod.ext <;> rcases e with eq | eq <;> simp [encode,f,eq,physical]
  have num := occupation xs A a b
  rw [← rep,h.ordinary.num,h.ordinary.stock,h.withC.num,h.withC.stock] at num
  exact ⟨A,rep,num⟩

private theorem bracket (x n : Nat) (hn : 0 < n) :
    x/n*n ≤ x ∧ x < (x/n+1)*n := by
  exact ⟨Nat.div_mul_le_self x n, Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hn⟩

def lastIndex (m k q e : Nat) := q*k + (e-m)

theorem adjacent_coordinates {m k B t q e : Nat} {Y : ι → Bundle}
    (hm : 0 < m) (hk : 0 < k) (hB : B = q*m + q*k + e) (he : e < m+k)
    (ht : t < lastIndex m k q e)
    (before : Balanced xs X m k B t) (after : Balanced xs Y m k B (t+1)) :
    ∃ (a b : Nat) (A B' : ι → Role),
      b+1 ≤ a ∧ X = physical a b ∘ A ∧ Y = physical a b ∘ B' ∧ Adjacent xs A B' := by
  unfold lastIndex at ht
  let a := (B-(t+1))/m
  let b := t/k
  have ba : a*m ≤ B-(t+1) ∧ B-(t+1) < (a+1)*m := bracket _ _ hm
  have bb : b*k ≤ t ∧ t < (b+1)*k := bracket _ _ hk
  have sep : b+1 ≤ a := by
    by_cases lt : t < q*k
    · have h₁ : b < q := by
        by_cases hb : q ≤ b
        · have hi := Nat.mul_le_mul_right k hb
          omega
        · omega
      have h₂ : q ≤ a := by
        by_cases ha : a+1 ≤ q
        · have hi := Nat.mul_le_mul_right m ha
          omega
        · omega
      omega
    · have h₁ : b ≤ q := by
        by_cases hb : q+1 ≤ b
        · have hi := Nat.mul_le_mul_right k hb
          rw [Nat.succ_mul] at hi
          omega
        · omega
      have h₂ : q < a := by
        by_cases ha : a+1 ≤ q+1
        · have hi := Nat.mul_le_mul_right m ha
          rw [Nat.succ_mul q m] at hi
          omega
        · omega
      omega
  obtain ⟨U,ex,u₀,u₁,u₂,u₃⟩ := representation (a:=a) (b:=b) before
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨V,ey,v₀,v₁,v₂,v₃⟩ := representation (a:=a) (b:=b) after
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨a,b,U,V,sep,ex,ey,?_⟩
  constructor <;> omega

/-- Remove exactly one copy of a type present in the target. -/
inductive Delete : Bundle → Bundle → Prop where
  | takeB (n : Nat) (c : Bool) : Delete (n+1,c) (n,c)
  | takeC (n : Nat) : Delete (n,true) (n,false)

def EFX (xs : List ι) (ρ K : ι → Int) (X : ι → Bundle) : Prop :=
  ∀ i, i ∈ xs → ∀ j, j ∈ xs → ∀ Y, Delete (X j) Y → value ρ K i Y ≤ value ρ K i (X i)

def Failure (xs : List ι) (ρ K : ι → Int) (X : ι → Bundle) (c : Bool) : Prop :=
  ∃ i, i ∈ xs ∧ (X i).2 = c ∧ ∃ j, j ∈ xs ∧ ∃ Y,
    Delete (X j) Y ∧ value ρ K i (X i) < value ρ K i Y

private theorem deleted {x y : Bundle} (h : Delete x y) :
    (x.1 = y.1 + 1 ∧ x.2 = y.2) ∨
    (x.2 = true ∧ y.2 = false ∧ x.1 = y.1) := by
  cases h <;> simp

private theorem scale_mono {y z : Nat} {v : Int} (h : y ≤ z) (hv : 0 ≤ v) :
    (y : Int) * v ≤ (z : Int) * v :=
  Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) hv

private theorem physical_bounds (a b : Nat) (r : Role) :
    ((physical a b r).2 = false ∧ a ≤ (physical a b r).1 ∧ (physical a b r).1 ≤ a+1) ∨
    ((physical a b r).2 = true ∧ b ≤ (physical a b r).1 ∧ (physical a b r).1 ≤ b+1) := by
  cases r <;> simp [physical]

/-- A single ceiling on each type of remainder at both adjacent assignments. -/
private theorem deletion_bound {a b : Nat} (sep : b+1 ≤ a) {i : ι} (pos : 0 ≤ ρ i)
    {r : Role} {Y : Bundle} (hd : Delete (physical a b r) Y) :
    value ρ K i Y ≤ (a : Int) * ρ i ∨ value ρ K i Y ≤ (b : Int) * ρ i + K i := by
  have caps := physical_bounds a b r
  have how := deleted hd
  cases f : Y.2 with
  | false =>
    left
    have bound : Y.1 ≤ a := by
      cases p : (physical a b r).2 <;> simp [f,p] at caps how <;> omega
    simpa [value,f] using scale_mono bound pos
  | true =>
    right
    simp [f] at how
    simp [how.2] at caps
    have cmp := scale_mono (show Y.1 ≤ b by omega) pos
    simp [value,f]
    omega

private theorem early_witness {a b : Nat} {A : ι → Role}
    (sep : b+1 ≤ a) (pos : ∀ i, 0 ≤ ρ i)
    (h : Failure xs ρ K (physical a b ∘ A) true) :
    ∃ i, i ∈ xs ∧ Carries (A i) ∧ score ρ (offset ρ K a b) i (A i) < 0 := by
  obtain ⟨i,mi,ic,_,_,Y,hd,lt⟩ := h
  simp only [Function.comp_apply] at ic hd lt
  have c : Carries (A i) := by
    cases e : A i <;> simp [e,physical,Carries] at ic ⊢
  have cap := deletion_bound (K:=K) sep (pos i) hd
  have upper := physical_bounds a b (A i)
  simp [ic] at upper
  have lower := scale_mono (show b ≤ (physical a b (A i)).1 by omega) (pos i)
  have pay : (b : Int) * ρ i + K i ≤ value ρ K i (physical a b (A i)) := by
    simp [value,ic]
    omega
  refine ⟨i,mi,c,?_⟩
  have hval := role_value (ρ:=ρ) (K:=K) a b i (A i)
  omega

private theorem late_witness {a b : Nat} {A : ι → Role}
    (sep : b+1 ≤ a) (pos : ∀ i, 0 ≤ ρ i)
    (h : Failure xs ρ K (physical a b ∘ A) false) :
    ∃ i, i ∈ xs ∧ Ordinary (A i) ∧
       score ρ (offset ρ K a b) i (A i) < offset ρ K a b i := by
  obtain ⟨i,mi,ic,_,_,Y,hd,lt⟩ := h
  simp only [Function.comp_apply] at ic hd lt
  have c : Ordinary (A i) := by
    cases e : A i <;> simp [e,physical,Ordinary] at ic ⊢
  have cap := deletion_bound (K:=K) sep (pos i) hd
  have upper := physical_bounds a b (A i)
  simp [ic] at upper
  have lower := scale_mono (show a ≤ (physical a b (A i)).1 by omega) (pos i)
  have pay : (a : Int) * ρ i ≤ value ρ K i (physical a b (A i)) := by
    simpa [value,ic] using lower
  refine ⟨i,mi,c,?_⟩
  have hval := role_value (ρ:=ρ) (K:=K) a b i (A i)
  unfold offset at hval ⊢
  omega

private theorem differs_by_one {c : Bool} {size total : Nat}
    (h : Layer xs X c size total) {i j : ι}
    (hi : (X i).2 = c) (hj : (X j).2 = c) : (X j).1 ≤ (X i).1+1 := by
  have a := (h.near i hi).2
  have b := (h.near j hj).1
  by_cases e : (X j).1 ≤ (X i).1+1
  · exact e
  have m := Nat.mul_le_mul_right size (show (X i).1+1+1 ≤ (X j).1 by omega)
  rw [Nat.succ_mul] at m
  omega

theorem initial_ordinary {m k B : Nat} (pos : ∀ i, 0 ≤ ρ i)
    (h : Balanced xs X m k B 0) : ¬ Failure xs ρ K X false := by
  rintro ⟨i,_,ic,j,_,Y,hd,lt⟩
  have casesY := deleted hd
  have cap : Y.2 = false ∧ Y.1 ≤ (X i).1 := by
    cases c : (X j).2 with
    | false =>
      have gap := differs_by_one h.ordinary ic c
      simp [c] at casesY
      exact ⟨casesY.2,by omega⟩
    | true =>
      have zero := uniform_high (d:=0) h.withC (by simp) c
      rcases casesY with e | e
      · omega
      · exact ⟨e.2.1,by omega⟩
  have cmp := scale_mono cap.2 (pos i)
  simp [value,ic,cap.1] at lt
  omega

private theorem strict_count {p q : ι → Bool} {i : ι}
    (inc : ∀ j, j ∈ xs → p j = true → q j = true)
    (mi : i ∈ xs) (no : p i = false) (yes : q i = true) :
    xs.countP p < xs.countP q := by
  induction xs with
  | nil => simp at mi
  | cons a xs ih =>
    have rest : ∀ j, j ∈ xs → p j = true → q j = true :=
      fun j hj => inc j (by simp [hj])
    rw [List.countP_cons,List.countP_cons]
    rcases List.mem_cons.mp mi with e | mi
    · subst a
      have n := List.countP_mono_left rest
      simp [no,yes]
      omega
    · have n := ih rest mi
      have h := inc a (by simp)
      cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at h ⊢ <;> omega

def strongCount (xs : List ι) (ρ K : ι → Int) :=
  xs.countP (fun i => decide (ρ i ≤ K i))

private theorem strong_outside {m k B t : Nat} (h : Balanced xs X m k B t)
    (strong : k ≤ strongCount xs ρ K) {i : ι} (mi : i ∈ xs) (ci : (X i).2 = true)
    (weak : K i < ρ i) : ∃ j, j ∈ xs ∧ (X j).2 = false ∧ ρ j ≤ K j := by
  by_cases ex : ∃ j, j ∈ xs ∧ (X j).2 = false ∧ ρ j ≤ K j
  · exact ex
  · let p := fun j => decide (ρ j ≤ K j)
    let q := fun j => decide ((X j).2 = true)
    have inc : ∀ j, j ∈ xs → p j = true → q j = true := by
      intro j mj hj
      have uj : ρ j ≤ K j := of_decide_eq_true hj
      cases f : (X j).2 with
      | false => exact (ex ⟨j,mj,f,uj⟩).elim
      | true => exact decide_eq_true f
    have key : strongCount xs ρ K < people xs X true :=
      strict_count inc mi (by simp [Int.not_le.mpr weak]) (by simp [ci])
    rw [h.withC.num] at key
    omega

private theorem strong_swap (opt : StrictOpt (value ρ K) X)
    {i j : ι} (ci : (X i).2 = true) (oj : (X j).2 = false)
    (weak : K i < ρ i) (strong : ρ j ≤ K j) :
    (X j).1 ≠ (X i).1 + 1 := by
  intro d
  have ne : X i ≠ X j := by
    intro eq
    rw [eq,oj] at ci
    contradiction
  have key := exchange opt ne
  simp [value,ci,oj,d,Int.add_mul] at key
  omega

theorem final_C {m k B q e : Nat}
    (pos : ∀ i, 0 ≤ ρ i) (nonneg : ∀ i, 0 ≤ K i)
    (hB : B = q*m + q*k + e) (he : e < m+k)
    (strong : k ≤ strongCount xs ρ K)
    (h : Balanced xs X m k B (lastIndex m k q e))
    (opt : StrictOpt (value ρ K) X) :
    ¬ Failure xs ρ K X true := by
  unfold lastIndex at h
  rintro ⟨i,mi,ic,j,_,Y,hd,lt⟩
  have lr := uniform_low (d:=q) h.withC (by omega) ic
  have caps (l : ι) : (X l).1 ≤ q+1 := by
    cases f : (X l).2 with
    | true => exact uniform_high h.withC (by rw [Nat.succ_mul];omega) f
    | false => exact uniform_high h.ordinary (by rw [Nat.succ_mul];omega) f
  have ux := caps j
  have hi := nonneg i
  have gt : (X i).1 < Y.1 := by
    by_cases good : Y.1 ≤ (X i).1
    · have cmp := scale_mono good (pos i)
      cases c : Y.2 <;> simp [value,ic,c] at lt <;> omega
    · omega
  have removed := deleted hd
  have last : (X j).2 = true ∧ Y.2 = false ∧ (X j).1 = Y.1 := by
    rcases removed with h₀ | h₀
    · omega
    · exact h₀
  have yi : (X i).1 = q := by omega
  have yy : Y.1 = q+1 := by omega
  have weak : K i < ρ i := by
    simp [value,ic,last.2.1,yy,yi,Int.add_mul] at lt
    omega
  obtain ⟨w,_,ow,sw⟩ := strong_outside h strong mi ic weak
  have overshoot : m < e := by
    by_cases hm : m < e
    · exact hm
    have u := uniform_high (d:=q) h.withC (by omega) last.1
    omega
  have low := uniform_low (d:=q+1) h.ordinary (by rw [Nat.succ_mul];omega) ow
  have top := caps w
  exact strong_swap opt ic ow weak sw (by omega)

private theorem safe_iff : EFX xs ρ K X ↔ ¬ Failure xs ρ K X true ∧ ¬ Failure xs ρ K X false := by
  constructor
  · intro h
    constructor <;> rintro ⟨i,mi,_,j,mj,Y,hd,lt⟩ <;> exact Int.not_le.mpr lt (h i mi j mj Y hd)
  · rintro ⟨noC,noO⟩ i mi j mj Y hd
    apply Int.le_of_not_gt
    intro lt
    cases flag : (X i).2 with
    | true => exact noC ⟨i,mi,flag,j,mj,Y,hd,lt⟩
    | false => exact noO ⟨i,mi,flag,j,mj,Y,hd,lt⟩

/-- For B = q(m+k)+e, search the balanced range from zero to
qk + max(0,e-m). Given a strict optimum at each stage, one stage
has literal EFX for all physical B and C deletions. -/
theorem balanced_checkpoint {m k B q e : Nat}
    (hm : 0 < m) (hk : 0 < k) (hB : B = q*m + q*k + e) (he : e < m+k)
    (pos : ∀ i, 0 ≤ ρ i) (nonneg : ∀ i, 0 ≤ K i)
    (strong : k ≤ strongCount xs ρ K)
    (X : Nat → ι → Bundle)
    (stage : ∀ t, t ≤ lastIndex m k q e →
      Balanced xs (X t) m k B t ∧ StrictOpt (value ρ K) (X t)) :
    ∃ t, t ≤ lastIndex m k q e ∧ EFX xs ρ K (X t) := by
  suffices h : ∃ t, t ≤ lastIndex m k q e ∧
      ¬ Failure xs ρ K (X t) true ∧ ¬ Failure xs ρ K (X t) false by
    obtain ⟨t,ht,good⟩ := h
    exact ⟨t,ht,safe_iff.mpr good⟩
  apply optimal_checkpoint (xs:=xs) (ρ:=ρ)
    (badC:=fun t => Failure xs ρ K (X t) true)
    (badO:=fun t => Failure xs ρ K (X t) false) pos
  · exact initial_ordinary pos (stage 0 (Nat.zero_le _)).1
  · obtain ⟨last,opt⟩ := stage _ (Nat.le_refl _)
    exact final_C pos nonneg hB he strong last opt
  · intro t ht
    obtain ⟨h₁,opt₁⟩ := stage t (by omega)
    obtain ⟨h₂,opt₂⟩ := stage (t+1) ht
    obtain ⟨a,b,U,V,sep,ex,ey,h⟩ := adjacent_coordinates hm hk hB he ht h₁ h₂
    rw [ex] at opt₁
    rw [ey] at opt₂
    refine ⟨offset ρ K a b,U,V,h,physical_opt opt₁,physical_opt opt₂,?_,?_⟩
    · rw [ex]
      exact early_witness sep pos
    · rw [ey]
      exact late_witness sep pos

theorem ordinary_dominates {m k B q e t : Nat} (hB : B = q*m + q*k + e)
    (he : e < m+k) (ht : t ≤ lastIndex m k q e) (h : Balanced xs X m k B t)
    {i j : ι} (ic : (X i).2 = true) (jo : (X j).2 = false) :
    (X i).1 ≤ (X j).1 := by
  unfold lastIndex at ht
  by_cases early : t ≤ q*k
  · exact Nat.le_trans (uniform_high h.withC early ic)
      (uniform_low (d:=q) h.ordinary (by omega) jo)
  · exact Nat.le_trans (uniform_high (d:=q+1) h.withC (by rw [Nat.succ_mul];omega) ic)
      (uniform_low (d:=q+1) h.ordinary (by rw [Nat.succ_mul];omega) jo)

/-- A row whose C was artificially raised cannot own C at a successful
checkpoint if it remains below its B and below every strong C value. -/
theorem excludes_raised {m k B q e t : Nat}
    (hB : B = q*m + q*k + e) (he : e < m+k)
    (ht : t ≤ lastIndex m k q e) (h : Balanced xs X m k B t)
    (pos : ∀ i, 0 ≤ ρ i) (strong : k ≤ strongCount xs ρ K)
    (opt : StrictOpt (value ρ K) X) (fair : EFX xs ρ K X)
    {i : ι} (mi : i ∈ xs) (weak : K i < ρ i)
    (lower : ∀ j, ρ j ≤ K j → K i < K j) : (X i).2 = false := by
  cases ci : (X i).2 with
  | false => rfl
  | true =>
    obtain ⟨j,mj,oj,sj⟩ := strong_outside h strong mi ci weak
    have lo := ordinary_dominates hB he ht h ci oj
    have hi : (X j).1 ≤ (X i).1 + 1 := by
      by_cases cmp : (X j).1 ≤ (X i).1 + 1
      · exact cmp
      have d : Delete (X j) ((X j).1-1,false) := by
        have ex := Delete.takeB ((X j).1-1) false
        have one : ((X j).1-1+1,false) = X j := by apply Prod.ext <;> simp [oj] <;> omega
        rwa [one] at ex
      have key := fair i mi j mj _ d
      have tiny := scale_mono (show (X i).1+1 ≤ (X j).1-1 by omega) (pos i)
      simp [value,ci] at key
      simp [Int.add_mul] at tiny
      omega
    have ne := strong_swap opt ci oj weak sj
    have equal : (X j).1 = (X i).1 := by omega
    have distinct : X i ≠ X j := by
      intro eq
      rw [eq,oj] at ci
      contradiction
    have key := exchange opt distinct
    have big := lower j sj
    simp [value,ci,oj,equal] at key
    omega

theorem restore_EFX {κ : ι → Int} (h : EFX xs ρ K X)
    (weaken : ∀ i, κ i ≤ K i)
    (unchanged : ∀ i, i ∈ xs → (X i).2 = true → κ i = K i) :
    EFX xs ρ κ X := by
  intro i mi j mj Y hd
  have key := h i mi j mj Y hd
  have kept : value ρ κ i (X i) = value ρ K i (X i) := by
    cases e : (X i).2 with
    | false => simp [value,e]
    | true => simp [value,e,unchanged i mi e]
  rw [kept]
  apply Int.le_trans _ key
  cases e : Y.2 <;> simp [value,e,weaken]

end Physical

/-! ## A source under arbitrary A heights

The potential added by each A height is the same for all observers after
normalization. Agents sharing a base can have unequal heights. Test the
lowest one, and its envier then envies every holder of that base.
-/
section Sources

variable {ι β : Type} {xs : List ι} {X : ι → β} {v : ι → β → Int} {h : ι → Int}

def Unenvied (X : ι → β) (v : ι → β → Int) (h : ι → Int) (j : ι) : Prop :=
  ∀ i, v i (X j) + h j ≤ v i (X i) + h i

private def Walk (X : ι → β) (v : ι → β → Int) (h : ι → Int) : β → List ι → Prop
  | _, [] => True
  | p, i :: l =>
    (∀ j, X j = p → v i (X i) + h i < v i p + h j) ∧ Walk X v h (X i) l

private theorem walk_prefix {p : β} {l t : List ι} (hw : Walk X v h p (l ++ t)) :
    Walk X v h p l := by
  induction l generalizing p with
  | nil => trivial
  | cons i l ih =>
    simp only [List.cons_append, Walk] at hw ⊢
    exact ⟨hw.1,ih hw.2⟩

/-- Only the two endpoint heights survive summation along a walk. -/
private theorem walk_improves (i j : ι) (l : List ι)
    (hw : Walk X v h (X i) (l ++ [j])) :
    ((l ++ [j]).zipWith v ((l ++ [j]).map X)).sum + h j <
      ((l ++ [j]).zipWith v (X i :: l.map X)).sum + h i := by
  induction l generalizing i with
  | nil =>
    simp only [List.nil_append,Walk] at hw
    simpa using hw.1 i rfl
  | cons x l ih =>
    simp only [List.cons_append,Walk] at hw
    have first := hw.1 i rfl
    have rest := ih x hw.2
    simp only [List.cons_append,List.map_cons,List.zipWith_cons_cons,List.sum_cons]
    omega

private theorem no_return (opt : StrictOpt v X) {l : List ι} {i : ι}
    (hw : Walk X v h (X i) l) (nd : (l.map X).Nodup) : X i ∉ l.map X := by
  intro mem
  obtain ⟨j,mj,e⟩ := List.mem_map.mp mem
  obtain ⟨s,t,eq⟩ := List.mem_iff_append.mp mj
  rw [eq, ← e, show s ++ j :: t = (s ++ [j]) ++ t by simp] at hw
  rw [eq, show s ++ j :: t = (s ++ [j]) ++ t by simp, List.map_append] at nd
  have path := walk_prefix hw
  have gain := walk_improves j j s path
  have perm : ((s ++ [j]).map X).Perm (X j :: s.map X) := by
    rw [List.map_append]
    exact List.perm_append_comm (l₁:=s.map X) (l₂:=[X j])
  have ne : (s ++ [j]).map X ≠ X j :: s.map X := by
    intro e
    rw [e] at gain
    omega
  have strict := opt _ _ (List.nodup_append.mp nd).1 perm ne
  omega

private theorem bound_length [DecidableEq β] {l domain : List β}
    (nd : l.Nodup) (sub : ∀ x, x ∈ l → x ∈ domain) : l.length ≤ domain.length := by
  induction l generalizing domain with
  | nil => simp
  | cons p l ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have has := sub p (by simp)
    have subset : ∀ x, x ∈ l → x ∈ domain.erase p := by
      intro x hx
      have ne : x ≠ p := by
        intro eq
        subst x
        contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub x (by simp [hx]))
    have key := ih nd' subset
    rw [List.length_erase_of_mem has] at key
    have nonempty : 0 < domain.length := List.length_pos_of_mem has
    simp only [List.length_cons]
    omega

private theorem min_height (l : List ι) (h : ι → Int) (P : ι → Prop)
    (ex : ∃ i, i ∈ l ∧ P i) : ∃ i, i ∈ l ∧ P i ∧ ∀ j, j ∈ l → P j → h i ≤ h j := by
  induction l with
  | nil => simp at ex
  | cons a l ih =>
    by_cases existsTail : ∃ i, i ∈ l ∧ P i
    · obtain ⟨i,mi,pi,le⟩ := ih existsTail
      by_cases small : P a ∧ h a ≤ h i
      · refine ⟨a,by simp,small.1,?_⟩
        intro j mj pj
        rcases List.mem_cons.mp mj with rfl | mj
        · exact Int.le_refl _
        · exact Int.le_trans small.2 (le j mj pj)
      · refine ⟨i,by simp [mi],pi,?_⟩
        intro j mj pj
        rcases List.mem_cons.mp mj with eq | mj
        · subst j
          have n : ¬ h a ≤ h i := fun ha => small ⟨pj,ha⟩
          omega
        · exact le j mj pj
    · obtain ⟨i,mi,pi⟩ := ex
      have eq : ∀ j, j ∈ a :: l → P j → j = a := by
        intro j mj pj
        exact (List.mem_cons.mp mj).resolve_right (fun m => existsTail ⟨j,m,pj⟩)
      have same := eq i mi pi
      refine ⟨i,mi,pi,?_⟩
      intro j mj pj
      rw [same,eq j mj pj]
      exact Int.le_refl _

/-- An optimal assignment of bases always has an unenvied position
after adding arbitrary common-value heights, even with duplicates. -/
theorem source [DecidableEq β] (opt : StrictOpt v X)
    (cover : ∀ i, i ∈ xs) (start : ι) (h : ι → Int) :
    ∃ i, Unenvied X v h i := by
  by_cases ex : ∃ i, Unenvied X v h i
  · exact ex
  have pred (i : ι) : ∃ j, ∀ l, X l = X i → v j (X j) + h j < v j (X i) + h l := by
    obtain ⟨k,_,eq,lowest⟩ := min_height xs h (fun l => X l = X i) ⟨i,cover i,rfl⟩
    by_cases incoming : ∃ j, v j (X j) + h j < v j (X k) + h k
    · obtain ⟨j,lt⟩ := incoming
      refine ⟨j,?_⟩
      intro l el
      rw [eq] at lt
      have le := lowest l (cover l) el
      omega
    · exact (ex ⟨k, fun j => Int.le_of_not_gt (fun lt => incoming ⟨j,lt⟩)⟩).elim
  have build (n : Nat) (i : ι) :
      ∃ l, Walk X v h (X i) l ∧ (l.map X).Nodup ∧ l.length = n := by
    induction n generalizing i with
    | zero => exact ⟨[],by trivial,by simp,rfl⟩
    | succ n ih =>
      obtain ⟨j,envies⟩ := pred i
      obtain ⟨l,path,nd,len⟩ := ih j
      exact ⟨j::l,⟨envies,path⟩,List.nodup_cons.mpr ⟨no_return opt path nd,nd⟩,by simp [len]⟩
  obtain ⟨l,_,nd,len⟩ := build (xs.length+1) start
  have sub : ∀ b, b ∈ l.map X → b ∈ xs.map X := by
    intro b mb
    obtain ⟨i,_,eq⟩ := List.mem_map.mp mb
    exact List.mem_map.mpr ⟨i,cover i,eq⟩
  have fin := bound_length nd sub
  simp [len] at fin
  omega

end Sources


/-! ## Adding the A stock and restoring C values -/
section Heights
variable {ι : Type} {xs : List ι} {X : ι → Bundle}
variable {ρ K κ : ι → Int} {a : Int} {x : ι → Nat}

/-- A after normalization has the same value a in every row.
The first test deletes an A, the second deletes either a B or the C. -/
def Fair (xs : List ι) (a : Int) (ρ K : ι → Int) (X : ι → Bundle) (x : ι → Nat) : Prop :=
  ∀ i, i ∈ xs → ∀ j, j ∈ xs →
    (0 < x j → value ρ K i (X j) + (x j : Int)*a ≤ value ρ K i (X i) + (x i : Int)*a + a) ∧
    (∀ Y, Delete (X j) Y → value ρ K i Y + (x j : Int)*a ≤ value ρ K i (X i) + (x i : Int)*a)

def increment [DecidableEq ι] (x : ι → Nat) (j i : ι) :=
  if i = j then x i + 1 else x i

private theorem sum_increment [DecidableEq ι] (x : ι → Nat) (j : ι) (nd : xs.Nodup) :
    (xs.map (increment x j)).sum = (xs.map x).sum + if j ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih nd]
    by_cases e : i = j
    · subst j
      simp [increment,fresh]; omega
    · simp [increment,e,Ne.symm e,Nat.add_assoc]

private theorem paid {i : ι} (hr : a ≤ ρ i) (hk : a ≤ K i)
    {P Q : Bundle} (del : Delete P Q) : value ρ K i Q + a ≤ value ρ K i P := by
  cases del <;> simp [value,Int.add_mul] <;> omega

theorem add_one [DecidableEq ι] (ha : 0 ≤ a)
    (hr : ∀ i, a ≤ ρ i) (hk : ∀ i, a ≤ K i) (fair : Fair xs a ρ K X x)
    {j : ι} (safe : Unenvied X (value ρ K) (fun i => (x i : Int)*a) j) :
    Fair xs a ρ K X (increment x j) := by
  intro i mi l ml
  have own : (x i : Int)*a ≤ (increment x j i : Int)*a := by
    by_cases eq : i = j <;> simp [increment,eq,Int.add_mul] <;> omega
  by_cases eq : l = j
  · subst l
    have le := safe i
    change value ρ K i (X j) + (x j : Int)*a ≤ value ρ K i (X i) + (x i : Int)*a at le
    rw [show increment x j j = x j + 1 from if_pos rfl]
    simp only [Int.natCast_add, Int.natCast_one,Int.add_mul,Int.one_mul]
    constructor
    · intro; omega
    · intro Y del
      have cost := paid (hr i) (hk i) del
      omega
  · have same : increment x j l = x l := if_neg eq
    rw [same]
    obtain ⟨first,second⟩ := fair i mi l ml
    constructor
    · intro nonempty
      have := first nonempty
      omega
    · intro Y del
      have := second Y del
      omega

/-- Every additional A copy can be placed without changing the B,C allocation. -/
theorem extend [DecidableEq ι] (ha : 0 ≤ a) (hr : ∀ i, a ≤ ρ i) (hk : ∀ i, a ≤ K i)
    (nd : xs.Nodup) (cover : ∀ i, i ∈ xs) (start : ι)
    (opt : StrictOpt (value ρ K) X) (base : EFX xs ρ K X) (A : Nat) :
    ∃ x, (xs.map x).sum = A ∧ Fair xs a ρ K X x := by
  induction A with
  | zero =>
    refine ⟨fun _ => 0,?_,?_⟩
    · clear nd cover base
      induction xs <;> simp_all
    · intro i mi j mj
      simpa using base i mi j mj
  | succ A ih =>
    obtain ⟨x,stock,fair⟩ := ih
    obtain ⟨j,safe⟩ := source opt cover start (fun i => (x i : Int)*a)
    refine ⟨increment x j,?_,add_one ha hr hk fair safe⟩
    rw [sum_increment x j nd, stock, if_pos (cover j)]

theorem restore (fair : Fair xs a ρ K X x)
    (weaken : ∀ i, κ i ≤ K i)
    (unchanged : ∀ i, i ∈ xs → (X i).2 = true → κ i = K i) :
    Fair xs a ρ κ X x := by
  intro i mi j mj
  have kept : value ρ κ i (X i) = value ρ K i (X i) := by
    cases e : (X i).2 with
    | false => simp [value,e]
    | true => simp [value,e,unchanged i mi e]
  have mono (Y : Bundle) : value ρ κ i Y ≤ value ρ K i Y := by
    cases e : Y.2 <;> simp [value,e,weaken]
  rw [kept]
  obtain ⟨first,second⟩ := fair i mi j mj
  constructor
  · intro flag
    have := first flag
    have := mono (X j)
    omega
  · intro Y del
    have := second Y del
    have := mono Y
    omega


/-- Stock and literal EFX for all three types, with C represented by its flag. -/
def Solves (xs : List ι) (a : Int) (ρ κ : ι → Int) (A B k : Nat) (X : ι → Bundle)
    (x : ι → Nat) : Prop :=
  (xs.map x).sum = A ∧ goods xs X false + goods xs X true = B ∧
  people xs X true = k ∧ Fair xs a ρ κ X x

/-- The stage theorem does not require C to dominate A in the original
profile. Each row whose value was raised must still lie below every B.
This extra separation makes it possible to perturb the raised values. -/
theorem common_order_stages [DecidableEq ι] {m k B q e : Nat}
    (nd : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (hm : 0 < m) (hk : 0 < k) (hB : B = q*m + q*k + e) (he : e < m+k)
    (ha : 0 ≤ a) (hr : ∀ i, a ≤ ρ i) (hK : ∀ i, a ≤ K i)
    (strong : k ≤ strongCount xs ρ K)
    (weaken : ∀ i, κ i ≤ K i) (gap : ∀ i, κ i < K i → ∀ j, K i < ρ j)
    (X : Nat → ι → Bundle)
    (stage : ∀ t, t ≤ lastIndex m k q e →
      Balanced xs (X t) m k B t ∧ StrictOpt (value ρ K) (X t)) (A : Nat) :
    ∃ Y x, Solves xs a ρ κ A B k Y x := by
  have pos := fun i => Int.le_trans ha (hr i)
  have nonneg := fun i => Int.le_trans ha (hK i)
  obtain ⟨t,ht,fair⟩ := balanced_checkpoint hm hk hB he pos nonneg strong X stage
  obtain ⟨bal,opt⟩ := stage t ht
  have inhabited : ∃ i, i ∈ xs := by
    cases xs with
    | nil => simp [strongCount] at strong; omega
    | cons i _ => exact ⟨i,by simp⟩
  obtain ⟨start,_⟩ := inhabited
  obtain ⟨x,stock,valid⟩ := extend ha hr hK nd cover start opt fair A
  refine ⟨X t,x,stock,?_,bal.withC.num,restore valid weaken ?_⟩
  · rw [bal.ordinary.stock,bal.withC.stock]
    unfold lastIndex at ht
    omega
  · intro i mi ci
    by_cases cut : κ i < K i
    · have low := gap i cut
      have no := excludes_raised hB he ht bal pos strong opt fair mi (low i)
        (fun j sj => Int.lt_of_lt_of_le (low j) sj)
      rw [ci] at no
      contradiction
    · exact Int.le_antisymm (weaken i) (Int.le_of_not_gt cut)
end Heights


/-! ## Existence of optima for a prescribed multiset of bundles -/
section Assignment
variable {ι β : Type} {xs : List ι} {v : ι → β → Int}

def total (xs : List ι) (v : ι → β → Int) (X : ι → β) :=
  (xs.map fun i => v i (X i)).sum

private theorem perm_sum_int {l l' : List Int} (p : l.Perm l') : l.sum = l'.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem perm_sum_nat {l l' : List Nat} (p : l.Perm l') : l.sum = l'.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem total_split {l rest : List ι} (perm : xs.Perm (l ++ rest))
    (X : ι → β) (Y : List β) (eq : l.map X = Y) :
    total xs v X = (l.zipWith v Y).sum + total rest v X := by
  subst Y
  unfold total
  rw [perm_sum_int (perm.map _)]
  clear perm
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.cons_append,List.map_cons,List.zipWith_cons_cons,List.sum_cons,ih]
    omega

private theorem read_assignment [DecidableEq ι] [Inhabited β] (nd : xs.Nodup)
    (S : List β) (len : xs.length = S.length) : ∃ X : ι → β, xs.map X = S := by
  induction xs generalizing S with
  | nil =>
    have : S = [] := List.length_eq_zero_iff.mp len.symm
    exact ⟨fun _ => default, this.symm⟩
  | cons i xs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    cases S with
    | nil => simp at len
    | cons a S =>
      obtain ⟨X,eq⟩ := ih unique S (by simpa using len)
      let Y := fun j => if j = i then a else X j
      have same : xs.map Y = xs.map X := by
        apply List.map_congr_left
        intro j mj
        exact if_neg (by intro eq; subst j; contradiction)
      exact ⟨Y,by rw [List.map_cons,same,eq]; simp [Y]⟩

private theorem complement [DecidableEq ι] (l : List ι) (X : ι → β)
    (nd : (l.map X).Nodup) (sub : ∀ i, i ∈ l → i ∈ xs) :
    ∃ rest, xs.Perm (l ++ rest) := by
  induction l generalizing xs with
  | nil => exact ⟨xs,.refl _⟩
  | cons i l ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    have tail : ∀ j, j ∈ l → j ∈ xs.erase i := by
      intro j mj
      have ne : j ≠ i := by
        intro eq
        subst j
        exact fresh (List.mem_map_of_mem mj)
      exact (List.mem_erase_of_ne ne).mpr (sub j (by simp [mj]))
    obtain ⟨rest,perm⟩ := ih unique tail
    exact ⟨rest,(List.perm_cons_erase (sub i (by simp))).trans (perm.cons i)⟩

/-- A bounded, nonempty set of integral scores attains a maximum. -/
private theorem integral_max {α : Type} (P : α → Prop) (w : α → Int)
    (U : Int) (upper : ∀ a, P a → w a ≤ U) (init : α) (ok : P init) :
    ∃ a, P a ∧ ∀ b, P b → w b ≤ w a := by
  suffices h : ∀ n : Nat, ∀ a, P a → U ≤ w a + n →
      ∃ a, P a ∧ ∀ b, P b → w b ≤ w a by
    exact h (U-w init).toNat init ok (by omega)
  intro n
  induction n with
  | zero =>
    intro a pa ha
    exact ⟨a,pa,fun b pb => Int.le_trans (upper b pb) (by omega)⟩
  | succ n ih =>
    intro a pa ha
    by_cases better : ∃ b, P b ∧ w a < w b
    · obtain ⟨b,pb,lt⟩ := better
      exact ih b pb (by omega)
    · exact ⟨a,pa,fun b pb => Int.le_of_not_gt (fun lt => better ⟨b,pb,lt⟩)⟩

private theorem sum_bound {x : Nat} {l : List Nat} (mem : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · have := ih mem; omega

private theorem assignment_bound (v : ι → β → Int) (X : ι → β) (S : List β)
    (sub : ∀ i, i ∈ xs → X i ∈ S) :
    total xs v X ≤ (xs.map fun i => ((S.map fun p => (v i p).natAbs).sum : Int)).sum := by
  unfold total
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    have one := sum_bound (List.mem_map_of_mem (f:=fun p => (v i p).natAbs) (sub i (by simp)))
    have rest := ih (fun j mj => sub j (by simp [mj]))
    have le : v i (X i) ≤ (↑(v i (X i)).natAbs : Int) := Int.le_natAbs
    exact Int.add_le_add (Int.le_trans le (Int.ofNat_le.mpr one)) rest

/-- Optimize over permutations of an arbitrary list of positions.
A tie-free total is enough to obtain all the strict cycle inequalities. -/
theorem assign [DecidableEq ι] [Inhabited β] (nd : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (v : ι → β → Int) (S : List β) (len : xs.length = S.length)
    (unique : ∀ X Y, (xs.map X).Perm S → (xs.map Y).Perm S →
      total xs v X = total xs v Y → X = Y) :
    ∃ X, (xs.map X).Perm S ∧ StrictOpt v X := by
  obtain ⟨init,eq⟩ := read_assignment nd S len
  let P : (ι → β) → Prop := fun X => (xs.map X).Perm S
  have bound (X) (ok : P X) := assignment_bound (xs:=xs) v X S
    (fun _ mi => ok.mem_iff.mp (List.mem_map_of_mem mi))
  obtain ⟨X,ok,max⟩ := integral_max P (total xs v) _ bound init (by unfold P;rw [eq])
  refine ⟨X,ok,?_⟩
  intro l alt distinct perm ne
  obtain ⟨rest,split⟩ := complement l X distinct (fun i _ => cover i)
  have len' : (l ++ rest).length = (alt ++ rest.map X).length := by
    have := perm.length_eq
    simp at this ⊢
    omega
  obtain ⟨Y,eq⟩ := read_assignment (split.nodup nd) _ len'
  have y : l.map Y = alt ∧ rest.map Y = rest.map X := by
    rw [List.map_append] at eq
    have left := congrArg (List.take l.length) eq
    have right := congrArg (List.drop l.length) eq
    have la : l.length = alt.length := by simpa using perm.length_eq
    have lh : l.length = (l.map Y).length := (List.length_map Y).symm
    rw [lh,List.take_left] at left
    rw [lh,List.drop_left] at right
    rw [← lh,la,List.take_left] at left
    rw [← lh,la,List.drop_left] at right
    exact ⟨left,right⟩
  have okY : P Y := by
    apply List.Perm.trans (split.map Y)
    rw [eq]
    have ref := ((split.map X).symm.trans ok)
    rw [List.map_append] at ref
    exact (perm.symm.append_right _).trans ref
  have lt : total xs v Y < total xs v X := by
    have le := max Y okY
    have neq : total xs v X ≠ total xs v Y := by
      intro tie
      exact ne (by rw [unique X Y ok okY tie,y.1])
    omega
  have same : total rest v Y = total rest v X := by
    unfold total
    apply congrArg List.sum
    exact List.map_congr_left (fun i mi => congrArg (v i) (List.map_inj_left.mp y.2 i mi))
  rw [total_split split Y _ y.1,total_split split X _ rfl,same] at lt
  omega

end Assignment


/-! ## Balanced multisets for arbitrary stocks -/
section Slots
variable {ι : Type} {xs : List ι} {X : ι → Bundle}
variable {ρ K κ : ι → Int} {a : Int} {m k B t : Nat}

def slots (c : Bool) (n b : Nat) : List Bundle :=
  List.replicate (b%n) (b/n+1,c) ++ List.replicate (n-b%n) (b/n,c)

private theorem slot_length (c : Bool) (n b : Nat) (hn : 0 < n) :
    (slots c n b).length = n := by
  have := Nat.mod_lt b hn
  simp [slots]; omega

private theorem slot_flag {c : Bool} {n b : Nat} {p : Bundle}
    (mem : p ∈ slots c n b) : p.2 = c := by
  simp only [slots,List.mem_append,List.mem_replicate] at mem
  rcases mem with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl

private theorem slot_near {c : Bool} {n b : Nat} (hn : 0 < n) {p : Bundle}
    (mem : p ∈ slots c n b) :
    p.1 * n < b+n ∧ b < (p.1+1) * n := by
  have base := Nat.div_add_mod b n
  rw [Nat.mul_comm] at base
  have lt := Nat.mod_lt b hn
  simp only [slots,List.mem_append,List.mem_replicate] at mem
  rcases mem with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [Nat.succ_mul] <;> omega

private theorem replicate_sum (b n : Nat) : (List.replicate n b).sum = n*b := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

private theorem slot_goods (c : Bool) (n b : Nat) (hn : 0 < n) :
    ((slots c n b).map Prod.fst).sum = b := by
  have base := Nat.div_add_mod b n
  have rem := Nat.mod_lt b hn
  have split := Nat.add_mul (b%n) (n-b%n) (b/n)
  rw [Nat.add_sub_of_le (by omega)] at split
  simp only [slots,List.map_append,List.map_replicate,List.sum_append_nat,replicate_sum,
    Nat.mul_succ]
  omega

private theorem layer_of_slots {c : Bool} {n b : Nat} {other : List Bundle}
    (cover : ∀ i, i ∈ xs) (hn : 0 < n)
    (perm : (xs.map X).Perm (slots c n b ++ other))
    (disjoint : ∀ p, p ∈ other → p.2 ≠ c) : Layer xs X c n b := by
  constructor
  · let P := fun p : Bundle => decide (p.2 = c)
    have score := List.Perm.countP_eq P perm
    rw [List.countP_map,List.countP_append] at score
    have none : other.countP P = 0 := by
      clear perm score
      induction other with
      | nil => rfl
      | cons p l ih =>
        rw [List.countP_cons,ih (fun q hq => disjoint q (by simp [hq]))]
        simp [P,disjoint p (by simp)]
    have all : (slots c n b).countP P = n := by
      have := Nat.mod_lt b hn
      simp [slots,P,List.countP_replicate];omega
    rw [all,none,Nat.add_zero] at score
    exact score
  · let f := fun p : Bundle => if p.2 = c then p.1 else 0
    have score := perm_sum_nat (perm.map f)
    rw [List.map_map,List.map_append,List.sum_append_nat] at score
    have none : (other.map f).sum = 0 := by
      clear perm score
      induction other with
      | nil => rfl
      | cons p l ih =>
        rw [List.map_cons,List.sum_cons,ih (fun q hq => disjoint q (by simp [hq]))]
        simp [f,disjoint p (by simp)]
    have all : (slots c n b).map f = (slots c n b).map Prod.fst := by
      apply List.map_congr_left
      intro p hp
      exact if_pos (slot_flag hp)
    rw [all,slot_goods c n b hn,none,Nat.add_zero] at score
    exact score
  · intro i e
    have mem := perm.mem_iff.mp (List.mem_map_of_mem (cover i))
    exact slot_near hn ((List.mem_append.mp mem).resolve_right (fun h => disjoint _ h e))

theorem balanced_of_perm (cover : ∀ i, i ∈ xs) (hm : 0 < m) (hk : 0 < k)
    (perm : (xs.map X).Perm (slots false m (B-t) ++ slots true k t)) :
    Balanced xs X m k B t := by
  constructor
  · apply layer_of_slots cover hm perm
    intro p mem
    simp [slot_flag mem]
  · apply layer_of_slots cover hk (perm.trans List.perm_append_comm)
    intro p mem
    simp [slot_flag mem]

private theorem count_bound (cover : ∀ i, i ∈ xs)
    (stock : goods xs X false + goods xs X true = B) (i : ι) : (X i).1 ≤ B := by
  have raw : (X i).1 ≤ goods xs X (X i).2 := by
    apply sum_bound
    exact List.mem_map.mpr ⟨i,cover i,if_pos rfl⟩
  cases e : (X i).2 <;> rw [e] at raw <;> omega

/-- A sufficient genericity condition, later obtained by integer perturbations. -/
def Separated (xs : List ι) (ρ K : ι → Int) (B : Nat) : Prop :=
  ∀ X Y, (∀ i, (X i : Bundle).1 ≤ B) → (∀ i, (Y i : Bundle).1 ≤ B) →
    total xs (value ρ K) X = total xs (value ρ K) Y → X = Y

theorem balanced_optimum [DecidableEq ι] (nd : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (hm : 0 < m) (hk : 0 < k) (num : xs.length = m+k) (ht : t ≤ B)
    (sep : Separated xs ρ K B) :
    ∃ X, Balanced xs X m k B t ∧ StrictOpt (value ρ K) X := by
  let S := slots false m (B-t) ++ slots true k t
  have len : xs.length = S.length := by
    rw [num]
    simp [S,slot_length _ _ _ hm,slot_length _ _ _ hk]
  have bound (X : ι → Bundle) (perm : (xs.map X).Perm S) : ∀ i, (X i).1 ≤ B := by
    have h := balanced_of_perm cover hm hk perm
    apply count_bound cover
    rw [h.ordinary.stock,h.withC.stock]; omega
  obtain ⟨X,perm,opt⟩ := assign nd cover (value ρ K) S len
    (fun X Y pX pY => sep X Y (bound X pX) (bound Y pY))
  exact ⟨X,balanced_of_perm cover hm hk perm,opt⟩

theorem common_order_generic [DecidableEq ι] (nd : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (hm : 0 < m) (hk : 0 < k) (num : xs.length = m+k)
    (ha : 0 ≤ a) (hr : ∀ i, a ≤ ρ i) (hK : ∀ i, a ≤ K i)
    (strong : k ≤ strongCount xs ρ K)
    (weaken : ∀ i, κ i ≤ K i) (gap : ∀ i, κ i < K i → ∀ j, K i < ρ j)
    (sep : Separated xs ρ K B) (A : Nat) :
    ∃ Y x, Solves xs a ρ κ A B k Y x := by
  let q := B / (m+k)
  let e := B % (m+k)
  have he : e < m+k := Nat.mod_lt _ (by omega)
  have hB : B = q*m + q*k + e := by
    rw [← Nat.mul_add,Nat.mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have all (t : Nat) : ∃ X, t ≤ lastIndex m k q e →
      Balanced xs X m k B t ∧ StrictOpt (value ρ K) X := by
    by_cases ht : t ≤ lastIndex m k q e
    · unfold lastIndex at ht
      obtain ⟨X,ok⟩ := balanced_optimum nd cover hm hk num (t:=t) (by omega) sep
      exact ⟨X,fun _ => ok⟩
    · exact ⟨fun _ => (0,false),fun h => (ht h).elim⟩
  exact common_order_stages nd cover hm hk hB he ha hr hK strong weaken gap
    (fun t => Classical.choose (all t)) (fun t => Classical.choose_spec (all t)) A

end Slots


/-! ## Bounded integer perturbations

In one step all rows are scaled by the same positive integer M.
A low digit is then added to the B and C coefficients.  Decoding
a comparison can only turn strict inequalities into weak ones.
No limit or infinitesimal field is required.
-/
section Digits
variable {ι : Type} {xs : List ι} {X : ι → Bundle} {x : ι → Nat}
variable {a M : Int} {ρ K κ dr dc : ι → Int} {k A B : Nat}

def shift (M : Int) (r d : ι → Int) (i : ι) := M*r i + d i

private theorem read_le {u v d e : Int} (pos : 0 < M) (lo : 0 ≤ d) (hi : e < M)
    (le : M*u+d ≤ M*v+e) : u ≤ v := by
  by_cases wrong : v < u
  · have cmp := Int.mul_le_mul_of_nonneg_left (show v+1 ≤ u by omega) (Int.le_of_lt pos)
    rw [Int.mul_add,Int.mul_one] at cmp
    omega
  · omega

private theorem read_eq {u v d e : Int} (pos : 0 < M)
    (hd : 0 ≤ d ∧ d < M) (he : 0 ≤ e ∧ e < M) (eq : M*u+d = M*v+e) :
    u = v ∧ d = e := by
  have le := read_le pos hd.1 he.2 (Int.le_of_eq eq)
  have ge := read_le pos he.1 hd.2 (Int.le_of_eq eq.symm)
  have same := Int.le_antisymm le ge
  rw [same] at eq
  exact ⟨same,by omega⟩

private theorem shift_value (M : Int) (ρ K dr dc : ι → Int) (i : ι) (p : Bundle) :
    value (shift M ρ dr) (shift M K dc) i p =
      M * value ρ K i p + value dr dc i p := by
  cases flag : p.2 <;> simp [value,shift,flag,Int.mul_add,Int.mul_left_comm _ M] <;> omega

private theorem shift_height (M a : Int) (ρ K dr dc : ι → Int) (i : ι)
    (p : Bundle) (n : Nat) :
    value (shift M ρ dr) (shift M K dc) i p + (n : Int)*(M*a) =
      M*(value ρ K i p + (n : Int)*a) + value dr dc i p := by
  rw [shift_value,Int.mul_add,Int.mul_left_comm (n : Int) M]; omega

private theorem shift_total (M : Int) (ρ K dr dc : ι → Int) (X : ι → Bundle) :
    total xs (value (shift M ρ dr) (shift M K dc)) X =
      M * total xs (value ρ K) X + total xs (value dr dc) X := by
  unfold total
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [shift_value,Int.mul_add]
    omega

/-- Only the owner's low digit needs an upper bound when recovering EFX. -/
theorem recover (cover : ∀ i, i ∈ xs) (pos : 0 < M)
    (lo : ∀ i p, 0 ≤ value dr dc i p)
    (hi : ∀ i p, p.1 ≤ B → value dr dc i p < M)
    (sol : Solves xs (M*a) (shift M ρ dr) (shift M κ dc) A B k X x) :
    Solves xs a ρ κ A B k X x := by
  obtain ⟨ax,bx,cx,fair⟩ := sol
  refine ⟨ax,bx,cx,?_⟩
  intro i mi j mj
  have top := hi i (X i) (count_bound cover bx i)
  obtain ⟨one,other⟩ := fair i mi j mj
  constructor
  · intro positive
    have key := one positive
    rw [shift_height,shift_height] at key
    apply read_le pos (lo i (X j)) top
    rw [Int.mul_add M (value ρ κ i (X i) + (x i : Int)*a) a]
    omega
  · intro Y del
    have key := other Y del
    rw [shift_height,shift_height] at key
    exact read_le pos (lo i Y) top key

structure Admissible (xs : List ι) (k : Nat) (a : Int) (ρ κ K : ι → Int) : Prop where
  nonneg : 0 ≤ a
  high : ∀ i, a ≤ ρ i
  raised : ∀ i, a ≤ K i
  strong : k ≤ strongCount xs ρ K
  weak : ∀ i, κ i ≤ K i
  gap : ∀ i, κ i < K i → ∀ j, K i < ρ j

private theorem shift_strict {u v d e : Int} (pos : 0 < M) (lt : u < v)
    (hi : d < M) (lo : 0 ≤ e) : M*u+d < M*v+e := by
  apply Int.lt_of_not_ge
  intro wrong
  exact (Int.not_le.mpr lt) (read_le pos lo hi wrong)

/-- The low C digit is at least the low B digit, preserving all strong rows. -/
theorem shift_admissible (ad : Admissible xs k a ρ κ K) (pos : 0 < M)
    (digits : ∀ i, 0 ≤ dr i ∧ dr i ≤ dc i ∧ dc i < M) :
    Admissible xs k (M*a) (shift M ρ dr) (shift M κ dc) (shift M K dc) := by
  have nonneg := Int.le_of_lt pos
  constructor
  · exact Int.mul_nonneg nonneg ad.nonneg
  · intro i
    have le := Int.mul_le_mul_of_nonneg_left (ad.high i) nonneg
    have := digits i
    unfold shift
    omega
  · intro i
    have le := Int.mul_le_mul_of_nonneg_left (ad.raised i) nonneg
    have := digits i
    unfold shift
    omega
  · apply Nat.le_trans ad.strong
    unfold strongCount
    apply List.countP_mono_left
    intro i _ h
    simp only [decide_eq_true_eq,shift] at h ⊢
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left h nonneg) (digits i).2.1
  · intro i
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (ad.weak i) nonneg) (Int.le_refl _)
  · intro i lt j
    have old : κ i < K i := by
      have ne : κ i ≠ K i := by
        intro eq
        unfold shift at lt
        rw [eq] at lt
        omega
      have := ad.weak i
      omega
    exact shift_strict pos (ad.gap i old j) (digits i).2.2 (digits j).1


/-- One row records its entire base as a low digit. -/
def rowB [DecidableEq ι] (j i : ι) : Int := if i = j then 1 else 0
def rowC [DecidableEq ι] (B : Nat) (j i : ι) : Int := if i = j then (B : Int)+1 else 0
def radix (B : Nat) : Int := 2*(B : Int)+2

private theorem row_low [DecidableEq ι] (B : Nat) (j i : ι) (p : Bundle) :
    0 ≤ value (rowB j) (rowC B j) i p := by
  by_cases h : i = j <;> cases e : p.2 <;> simp [value,rowB,rowC,h,e] <;> omega

private theorem row_high [DecidableEq ι] (B : Nat) (j i : ι) (p : Bundle) (le : p.1 ≤ B) :
    value (rowB j) (rowC B j) i p < radix B := by
  by_cases h : i = j <;> cases e : p.2 <;> simp [value,rowB,rowC,h,e,radix] <;> omega

private theorem row_injective [DecidableEq ι] (j : ι) {p q : Bundle}
    (hp : p.1 ≤ B) (hq : q.1 ≤ B)
    (eq : value (rowB j) (rowC B j) j p = value (rowB j) (rowC B j) j q) :
    p = q := by
  apply Prod.ext <;> cases e : p.2 <;> cases f : q.2 <;>
    simp [value,rowB,rowC,e,f] at eq ⊢ <;> omega

private theorem row_total [DecidableEq ι] (nd : xs.Nodup) (B : Nat) (j : ι) (X : ι → Bundle) :
    total xs (value (rowB j) (rowC B j)) X =
      if j ∈ xs then value (rowB j) (rowC B j) j (X j) else 0 := by
  unfold total
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih nd]
    by_cases eq : i = j
    · subst i; simp [fresh]
    · have zero : value (rowB j) (rowC B j) i (X i) = 0 := by simp [value,rowB,rowC,eq]
      simp [zero,Ne.symm eq]

/-- Equal totals already force equality on each row in done. -/
def Resolved (xs done : List ι) (ρ K : ι → Int) (B : Nat) : Prop :=
  ∀ X Y, (∀ i, (X i : Bundle).1 ≤ B) → (∀ i, (Y i : Bundle).1 ≤ B) →
    total xs (value ρ K) X = total xs (value ρ K) Y → ∀ i, i ∈ done → X i = Y i

/-- The integer shift refines the hierarchy without losing a previous row. -/
theorem refine_row [DecidableEq ι] {done : List ι}
    (nd : xs.Nodup) {j : ι} (mem : j ∈ xs) (prev : Resolved xs done ρ K B) :
    Resolved xs (j :: done) (shift (radix B) ρ (rowB j)) (shift (radix B) K (rowC B j)) B := by
  intro X Y boundX boundY eq i mi
  rw [shift_total,shift_total,row_total nd B j X,row_total nd B j Y,if_pos mem,if_pos mem] at eq
  obtain ⟨main,digit⟩ := read_eq (show 0 < radix B by unfold radix;omega)
    ⟨row_low B j j _,row_high B j j _ (boundX j)⟩
    ⟨row_low B j j _,row_high B j j _ (boundY j)⟩ eq
  rcases List.mem_cons.mp mi with e | mi
  · subst i
    exact row_injective j (boundX j) (boundY j) digit
  · exact prev X Y boundX boundY main i mi

/-- Resolve all remaining ties, then undo the integer shifts. -/
private theorem finish_rows [DecidableEq ι] {m : Nat}
    (nd : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (hm : 0 < m) (hk : 0 < k) (num : xs.length = m+k)
    (todo done : List ι) (all : ∀ i, i ∈ todo ∨ i ∈ done)
    (ad : Admissible xs k a ρ κ K) (prev : Resolved xs done ρ K B) (A : Nat) :
    ∃ X x, Solves xs a ρ κ A B k X x := by
  induction todo generalizing done a ρ κ K with
  | nil =>
    have sep : Separated xs ρ K B := by
      intro X Y bx by' eq
      funext i
      exact prev _ _ bx by' eq i ((all i).resolve_left (by simp))
    exact common_order_generic nd cover hm hk num ad.nonneg ad.high ad.raised ad.strong
      ad.weak ad.gap sep A
  | cons j todo ih =>
    have full : ∀ i, i ∈ todo ∨ i ∈ j :: done := by
      intro i
      rcases all i with mem | mem
      · rcases List.mem_cons.mp mem with e | mem
        · exact Or.inr (by simp [e])
        · exact Or.inl mem
      · exact Or.inr (by simp [mem])
    have pos : 0 < radix B := by unfold radix; omega
    have digits (i : ι) : 0 ≤ rowB j i ∧ rowB j i ≤ rowC B j i ∧ rowC B j i < radix B := by
      by_cases e : i = j <;> simp [rowB,rowC,e,radix] <;> omega
    obtain ⟨X,x,sol⟩ := ih (j::done) full (shift_admissible ad pos digits)
      (refine_row nd (cover j) prev)
    exact ⟨X,x,recover cover pos (row_low B j) (row_high B j) sol⟩

theorem common_order_raised [DecidableEq ι] {m : Nat}
    (nd : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (hm : 0 < m) (hk : 0 < k) (num : xs.length = m+k)
    (ad : Admissible xs k a ρ κ K) (A B : Nat) :
    ∃ X x, Solves xs a ρ κ A B k X x := by
  exact finish_rows nd cover hm hk num xs [] (fun i => Or.inl (cover i)) ad
    (by intro _ _ _ _ _ _ mem; simp at mem) A

/-- Common B-over-A order for all stock sizes, arbitrary weak preferences
between C and the two other types.  The only C restriction is that at
least k agents weakly prefer C to B. Values are integral and A has
common value a after normalization. Ties are allowed throughout. -/
theorem common_order [DecidableEq ι] {m : Nat}
    (nd : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (hm : 0 < m) (hk : 0 < k) (num : xs.length = m+k)
    (ha : 0 ≤ a) (hr : ∀ i, a ≤ ρ i)
    (strong : k ≤ strongCount xs ρ κ) (A B : Nat) :
    ∃ X x, Solves xs a ρ κ A B k X x := by
  let M : Int := (B : Int)+2
  let d := fun _ : ι => (1 : Int)
  let R := shift M ρ d
  let C := shift M κ d
  let K := fun i => max (M*a) (C i)
  have pos : 0 < M := by unfold M;omega
  have high (i : ι) : M*a < R i := by
    have := Int.mul_le_mul_of_nonneg_left (hr i) (Int.le_of_lt pos)
    unfold R shift d
    omega
  have ad : Admissible xs k (M*a) R C K := by
    constructor
    · exact Int.mul_nonneg (Int.le_of_lt pos) ha
    · exact fun i => Int.le_of_lt (high i)
    · intro i; unfold K; omega
    · apply Nat.le_trans strong
      unfold strongCount
      apply List.countP_mono_left
      intro i _ h
      simp only [decide_eq_true_eq] at h ⊢
      have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt pos)
      unfold R K C shift d
      omega
    · intro i; unfold K; omega
    · intro i gap j
      have := high j
      unfold K at gap ⊢
      omega
  obtain ⟨X,x,sol⟩ := common_order_raised nd cover hm hk num ad A B
  have lo (i : ι) (p : Bundle) : 0 ≤ value d d i p := by
    cases e : p.2 <;> simp [value,d,e] <;> omega
  have hi (i : ι) (p : Bundle) (le : p.1 ≤ B) : value d d i p < M := by
    cases e : p.2 <;> simp [value,d,e,M] <;> omega
  exact ⟨X,x,recover cover pos lo hi sol⟩

end Digits


/-! ## Individual integral rows, including zero A values -/
section Individual
variable {ι : Type} {xs : List ι} {α ρ κ : ι → Int} {k m : Nat}

def worth (α ρ κ : ι → Int) (X : ι → Bundle) (x : ι → Nat) (i j : ι) : Int :=
  (x j : Int) * α i + ((X j).1 : Int) * ρ i + if (X j).2 then κ i else 0

def Exact (α ρ κ : ι → Int) (X : ι → Bundle) (x : ι → Nat) : Prop :=
  ∀ i j, (0 < x j → worth α ρ κ X x i j ≤ worth α ρ κ X x i i + α i) ∧
    (0 < (X j).1 → worth α ρ κ X x i j ≤ worth α ρ κ X x i i + ρ i) ∧
    ((X j).2 = true → worth α ρ κ X x i j ≤ worth α ρ κ X x i i + κ i)

/-- Normalize positive A values by a product of all other rows' entries.
The product is constructed inductively to avoid division. -/
private theorem common_multiple [DecidableEq ι] (xs : List ι) (α : ι → Int)
    (pos : ∀ i, 0 < α i) :
    ∃ (a : Int) (w : ι → Int), 0 < a ∧ (∀ i, 0 < w i) ∧ ∀ i, i ∈ xs → a = w i * α i := by
  induction xs with
  | nil => exact ⟨1,fun _ => 1,by decide,by simp,by simp⟩
  | cons j xs ih =>
    obtain ⟨a,w,ha,hw,eq⟩ := ih
    let z := fun i => if i=j then a else α j * w i
    refine ⟨α j * a,z,Int.mul_pos (pos j) ha,?_,?_⟩
    · intro i
      by_cases e : i=j
      · simpa [z,e] using ha
      · simpa [z,e] using Int.mul_pos (pos j) (hw i)
    · intro i mem
      by_cases e : i=j
      · simp [z,e,Int.mul_comm]
      · have mi := (List.mem_cons.mp mem).resolve_left e
        simp [z,e,Int.mul_assoc,← eq i mi]

private theorem all_deletions {a : Int} {X : ι → Bundle} {x : ι → Nat}
    (cover : ∀ i, i ∈ xs) (fair : Fair xs a ρ κ X x) (i j : ι) :
    let u := fun l => value ρ κ i (X l) + (x l : Int)*a
    (0 < x j → u j ≤ u i + a) ∧
    (0 < (X j).1 → u j ≤ u i + ρ i) ∧
    ((X j).2 = true → u j ≤ u i + κ i) := by
  obtain ⟨A,other⟩ := fair i (cover i) j (cover j)
  refine ⟨A,?_,?_⟩
  · intro pos
    -- Work with the actual B count to keep the observer's bundle unchanged.
    have del : Delete (X j) ((X j).1-1,(X j).2) := by
      have p := Delete.takeB ((X j).1-1) (X j).2
      rw [Nat.sub_add_cancel (by omega)] at p
      exact p
    have cmp := other _ del
    have eq : value ρ κ i (X j) = value ρ κ i ((X j).1-1,(X j).2) + ρ i := by
      have step : ((X j).1 : Int) = (((X j).1-1 : Nat) : Int)+1 := by omega
      simp only [value]
      rw [step,Int.add_mul,Int.one_mul]; omega
    dsimp only
    rw [eq]; omega
  · intro present
    have del : Delete (X j) ((X j).1,false) := by
      have p := Delete.takeC (X j).1
      rw [← present] at p
      exact p
    have cmp := other _ del
    simp [value,present] at cmp ⊢
    omega

private theorem b_sum (xs : List ι) (X : ι → Bundle) :
    (xs.map fun i => (X i).1).sum = goods xs X false + goods xs X true := by
  unfold goods
  induction xs with
  | nil => simp
  | cons i xs ih => cases c : (X i).2 <;> simp [c,ih] <;> omega

private theorem c_sum (xs : List ι) (X : ι → Bundle) :
    (xs.map fun i => if (X i).2 then (1 : Nat) else 0).sum = people xs X true := by
  unfold people
  induction xs with
  | nil => simp
  | cons i xs ih => cases c : (X i).2 <;> simp [c,ih] <;> omega

theorem strong_sum (xs : List ι) (ρ κ : ι → Int) :
    strongCount xs ρ κ = (xs.map fun i => if ρ i ≤ κ i then (1 : Nat) else 0).sum := by
  unfold strongCount
  induction xs with
  | nil => simp
  | cons i xs ih => simp [List.countP_cons,ih,Nat.add_comm]

private def mass (X : ι → Bundle) (x : ι → Nat) (j : ι) : Int :=
  (x j : Int) + ((X j).1 : Int) + if (X j).2 then 1 else 0

private def normalized (M : Int) (w r : ι → Int) (i : ι) : Int := w i * (M*r i + 1)

private theorem scaled_value (a M : Int) (w : ι → Int) (X : ι → Bundle) (x : ι → Nat)
    (i j : ι) (eq : a = normalized M w α i) :
    value (normalized M w ρ) (normalized M w κ) i (X j) + (x j : Int)*a =
    w i * (M * worth α ρ κ X x i j + mass X x j) := by
  have mult (n : Nat) (r : Int) :
      (n : Int)*(w i*(M*r+1)) = w i*(M*((n : Int)*r)) + w i*(n : Int) := by
    rw [Int.mul_left_comm (n : Int) (w i),Int.mul_add (n : Int),
      Int.mul_left_comm (n : Int) M,Int.mul_one,Int.mul_add]
  rw [eq]
  simp only [value,normalized,worth,mass,mult]
  cases e : (X j).2 <;> simp [Int.mul_add] <;> omega


/-- Finite integral version with arbitrary individual A values, including zero.
The result is an allocation of exactly A, B, k copies, with no more than one
C per person and every single-copy deletion tested. -/
theorem common_order_int [DecidableEq ι] (nd : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (hm : 0 < m) (hk : 0 < k) (num : xs.length = m+k)
    (ha : ∀ i, 0 ≤ α i) (hr : ∀ i, α i ≤ ρ i)
    (strong : k ≤ strongCount xs ρ κ) (A B : Nat) :
    ∃ (X : ι → Bundle) (x : ι → Nat),
      (xs.map x).sum = A ∧ (xs.map fun i => (X i).1).sum = B ∧
      (xs.map fun i => if (X i).2 then (1 : Nat) else 0).sum = k ∧ Exact α ρ κ X x := by
  let M : Int := (A : Int) + B + 3
  have pos : 0 < M := by unfold M; omega
  have nonneg := Int.le_of_lt pos
  have positive (i : ι) : 0 < M * α i + 1 := by
    have := Int.mul_nonneg nonneg (ha i); omega
  obtain ⟨a,w,pa,pw,coeff⟩ := common_multiple xs (fun i => M * α i + 1) positive
  have eq (i : ι) : a = normalized M w α i := coeff i (cover i)
  have monotone (i : ι) {r s : ι → Int} (le : r i ≤ s i) :
      normalized M w r i ≤ normalized M w s i := by
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt (pw i))
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left le nonneg) (Int.le_refl _)
  have high (i : ι) : a ≤ normalized M w ρ i := by
    rw [eq i]; exact monotone i (hr i)
  have fans : k ≤ strongCount xs (normalized M w ρ) (normalized M w κ) := by
    apply Nat.le_trans strong
    unfold strongCount
    apply List.countP_mono_left
    intro i _ h
    simp only [decide_eq_true_eq] at h ⊢
    exact monotone i h
  obtain ⟨X,x,stock,goods,people,fair⟩ :=
    common_order nd cover hm hk num (Int.le_of_lt pa) high fans A B
  refine ⟨X,x,stock,(b_sum xs X).trans goods,(c_sum xs X).trans people,?_⟩
  intro i j
  have height : x i ≤ A := by rw [← stock]; exact sum_bound (List.mem_map_of_mem (cover i))
  have width := count_bound cover goods i
  have small : mass X x i + 1 < M := by
    unfold mass M
    cases flag : (X i).2 <;> simp <;> omega
  have lo : 0 ≤ mass X x j := by
    unfold mass
    cases flag : (X j).2 <;> simp <;> omega
  let u := fun l => value (normalized M w ρ) (normalized M w κ) i (X l) + (x l : Int)*a
  have strip (r : ι → Int) (le : u j ≤ u i + normalized M w r i) :
      worth α ρ κ X x i j ≤ worth α ρ κ X x i i + r i := by
    unfold u at le
    rw [scaled_value a M w X x i j (eq i),scaled_value a M w X x i i (eq i)] at le
    unfold normalized at le
    rw [← Int.mul_add] at le
    have base := Int.le_of_mul_le_mul_left le (pw i)
    apply read_le pos lo small
    rw [Int.mul_add M (worth α ρ κ X x i i) (r i)]
    omega
  obtain ⟨delA,delB,delC⟩ := all_deletions cover fair i j
  exact ⟨fun h => strip α (by rw [← eq i]; exact delA h),
         fun h => strip ρ (delB h),fun h => strip κ (delC h)⟩

end Individual

end EFX.Roles

