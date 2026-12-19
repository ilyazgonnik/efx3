import EFX.Event
import EFX.Roll

/-!
All stages of the posted-price sweep. We do not assume monotonicity
or a generic order of events. A quota at the bottom of one stage is
transported from the next stage with exactly the same B count.
-/

noncomputable section
namespace EFX.Board
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)

def jump := ∃ q t, P.hasEvent q t

structure Cut (t : ℝ) (X : ι → Jump.Pick) : Prop where
  premium : 1 ≤ t
  quota : Jump.C X = P.s 2
  order : P.preferF P.d X
  choice : ∀ i, P.allowed P.d t P.d i (X i)
  short : Jump.B P.G P.d X < P.s 1

def cutoff := ∃ t X, P.Cut t X

variable {t M : ℝ} {q : ℕ} {Z : Finset ι}

theorem at_floor (ht : 1 ≤ t) (hs : P.stop P.d t) (h : P.under P.d t) :
    P.cutoff := by
  obtain ⟨X,⟨quota,order,j,_,floor,ok⟩,low⟩ := h
  obtain ⟨i,hi,le⟩ := hs (owners X) ((c_count X).symm.trans quota)
  have f := ok i
  rw [(mem_owners X i).mp hi,allowed] at f
  have e := le_antisymm (f.trans le) floor
  rw [e] at ok
  exact ⟨t,X,ht,quota,order,ok,low⟩

variable [Nonempty ι]

theorem roll_under (bad : ¬ Solvable P.v P.s) (nj : ¬ P.jump)
    (hm : P.ceiling M) (hq : q ≤ P.d) (endpt : P.under q 1) :
    P.under (q+1) M := by
  obtain ⟨Y,hy⟩ := P.select hm.1 (P.next_enough hm endpt)
  refine ⟨Y,hy,?_⟩
  obtain ⟨X,hx,low⟩ := endpt
  have prev := P.previous_quoted hm hy.2.2
  have quota := (P.previous_quota Y).trans hy.1
  obtain ⟨_,_,_,ok⟩ := hy.2.2
  rw [← P.previous_count hm ok]
  rcases lt_trichotomy (Jump.B P.G q (P.previous Y)) (P.s 1) with l|e|g
  · exact l
  · obtain ⟨_,_,hd,ok'⟩ := prev
    exact (bad (solves hq hd ok' quota e)).elim
  · exact (nj ⟨q,1,cross bad hq le_rfl hx low quota prev g⟩).elim

theorem stages (bad : ¬ Solvable P.v P.s) (nj : ¬ P.jump) (nc : ¬ P.cutoff)
    (hz : P.reserve Z) (stock : 0 < P.s 1) (hm : P.ceiling M)
    (q : ℕ) (lim : q ≤ P.d + 1) : P.under q M := by
  induction q with
  | zero => exact P.zero_under stock hm hz
  | succ q ih =>
    have hq : q ≤ P.d := by omega
    have start := ih (by omega)
    rcases P.traverse bad hz hq hm.1 start with fin | ⟨t,ht,_,under,hit⟩
    · exact P.roll_under bad nj hm hq fin
    rcases hit with over|⟨e,stop⟩
    · obtain ⟨X,hx,lo⟩ := under
      obtain ⟨Y,hy,hi⟩ := over
      exact (nj ⟨q,t,cross bad hq ht hx lo hy.1 hy.2.2 hi⟩).elim
    · subst q
      exact (nc (P.at_floor ht stop under)).elim

/-- The end state at common premium M is the limit of stage d at premium one. -/
theorem sweep (hz : P.reserve Z) (stock : 0 < P.s 1) :
    Solvable P.v P.s ∨ P.jump ∨ P.cutoff ∨ ∃ M, P.ceiling M ∧ P.under (P.d+1) M := by
  by_cases a : Solvable P.v P.s
  · exact Or.inl a
  by_cases b : P.jump
  · exact Or.inr (Or.inl b)
  by_cases c : P.cutoff
  · exact Or.inr (Or.inr (Or.inl c))
  obtain ⟨M,hm⟩ := P.ceiling_exists
  exact Or.inr (Or.inr (Or.inr ⟨M,hm,P.stages a b c hz stock hm _ le_rfl⟩))

end EFX.Board
