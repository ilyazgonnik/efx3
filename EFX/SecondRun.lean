import EFX.SecondRoles

/-! Stop the ordinary-source process at the first source carrying C,
without spending on C. With no active C this exhausts the full stock. -/
noncomputable section
namespace EFX.Board.BidFirst.Shifted
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r w b m z l n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}

variable {L : Frame P q t h X i j r a l w b m} {A V C : Finset ι} {Y W : Allocation ι}
variable {M c s N k : ℕ} {e : ι}

namespace Route
variable (R : Route L A z s c n Y)
include R

theorem permute (π : Equiv.Perm ι) (fix : ∀ v ∉ A, π v = v)
    (up : ∀ u, bill P u (Y u) ≤ bill P u (Y (π u))) :
    Route L A z s c n (Y ∘ π) := by
  refine ⟨R.side,fun u => (R.paid u).trans (up u),?_,?_⟩
  · intro u v
    apply Covered.mono _ (up u)
    rcases R.safe u (π v) with ok|⟨g,pos,ok⟩
    · exact Or.inl ok
    have out : π v ∉ A := fun h => R.side _ h g
    have same := π.injective (fix _ out)
    exact Or.inr ⟨same ▸ g,pos,ok⟩
  obtain ⟨d,V,C,H,cv,cc⟩ := R.roles
  obtain ⟨_,_,_,H',v',c'⟩ := H.change π fix
  exact ⟨_,_,_,H',v'.trans cv,c'.trans cc⟩

theorem advance (sel : Selected P q t h X a b e z) (depth : b < z)
    (room : n+1+z+1 ≤ w) (u : ι) (hu : u ∈ A)
    (src : ∀ v ∈ A, bill P v (Y u) ≤ bill P v (Y v)) :
    (0 < c ∧ ∀ v, P.K v ≤ bill P v (Y v)) ∨
    Route L A z s c (n+1) (give Y 1 u) := by
  have pol := policy L sel depth (show A.Nonempty from ⟨u,hu⟩) R.side room
  obtain ⟨d,V,C,F,cv,cc⟩ := R.roles
  by_cases ch : u ∈ C
  · left
    refine ⟨cc ▸ Finset.card_pos.mpr ⟨u,ch⟩,?_⟩
    intro v
    by_cases f : v ∈ A
    · have e := src v f
      rw [F.title _ ch,cb_bill,Nat.cast_zero,zero_mul,zero_add] at e
      exact e
    exact (pol.title v f).trans (R.paid v)
  right
  have ord : u = d ∨ u ∈ V := (F.cover u hu).imp_right (fun e => e.resolve_right ch)
  have sh : shape L z n (Y u) := by
    rcases ord with eq|m
    · subst u
      obtain ⟨x,_,cap,eq⟩ := F.donor
      exact Or.inl ⟨x,cap,eq⟩
    obtain ⟨x,_,cap,eq⟩ := F.low u m
    exact Or.inr ⟨x,cap,eq⟩
  have gain (v : ι) : bill P v (Y v) ≤ bill P v (give Y 1 u v) := by
    by_cases e : v = u
    · subst v
      rw [give,if_pos rfl,plus_b]
      exact le_add_of_nonneg_right (P.rho_pos _).le
    rw [give,if_neg e]
  refine ⟨R.side,fun v => (R.paid v).trans (gain v),?_,d,V,C,F.push u ord,cv,cc⟩
  intro i v
  apply Covered.mono _ (gain i)
  by_cases vu : v = u
  swap
  · rw [give,if_neg vu]; exact R.safe i v
  subst v
  rw [give,if_pos rfl]
  left
  by_cases f : i ∈ A
  · exact source_step (R.side i f) (pol.pair _ (Nat.lt_succ_self n) _ sh) (src _ f)
  exact (pol.outside _ (Nat.lt_succ_self n) _ sh i f).mono (R.paid i)

theorem run (sel : Selected P q t h X a b e z) (depth : b < z) (N : ℕ)
    (room : n+N+z+1 ≤ w) :
    ∃ W k, k ≤ N ∧ Route L A z s c (n+k) W ∧
      supply W = supply Y + parcel k 1 ∧ (∀ v ∉ A, W v = Y v) ∧
      (k = N ∨ (0 < c ∧ ∀ u, P.K u ≤ bill P u (W u))) := by
  induction N generalizing n Y with
  | zero => exact ⟨Y,0,le_rfl,R,by simp,fun _ _ => rfl,Or.inl rfl⟩
  | succ N ih =>
    obtain ⟨d,_,_,F,_,_⟩ := R.roles
    obtain ⟨π,fix,up,u,m,pay⟩ := source A ⟨d,F.marked⟩ (fun u v => bill P u (Y v))
    have same : supply (Y ∘ π) = supply Y := by
      funext p
      exact Equiv.sum_comp π (fun u => Y u p)
    rcases (R.permute π fix up).advance sel depth (by omega) u m pay with stop|next
    · exact ⟨_,0,Nat.zero_le _,R.permute π fix up,by simpa using same,
        fun v out => congrArg Y (fix v out),Or.inr stop⟩
    obtain ⟨W,k,kN,Q,count,fixed,last⟩ := ih next (by omega)
    have eq : n+1+k = n+(k+1) := by omega
    rw [eq] at Q
    refine ⟨W,k+1,by omega,Q,?_,?_,last.imp_left (fun h => by omega)⟩
    · rw [count,supply_give,same,parcel_succ]; ac_rfl
    intro v out
    rw [fixed v out,give,if_neg (show v ≠ u by rintro rfl; contradiction),
      Function.comp_apply,fix _ out]

end Route
end EFX.Board.BidFirst.Shifted
