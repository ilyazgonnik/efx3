import EFX.Phantom
import EFX.Award

noncomputable section
namespace EFX.Board
open Dense Sweep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

variable {x : ι → ℕ} {n : ℕ} {l : ι}

structure Move (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (l : ι)
    (π : Equiv.Perm ι) : Prop where
  bare : X (π l) = none
  other : ∀ a, a ≠ l → π a = a ∨
    (X a = none ∧ X (π a) = some true ∧ P.allowed q t h a (some true))

omit [DecidableEq ι] in
theorem Award.route {z : ℕ} (A : P.Award q t h X i l z) :
    ∃ π, P.Move q t h X l π := by
  classical
  rcases A.kind with c|⟨u,ch⟩
  · exact ⟨Equiv.refl _,c,fun _ _ => Or.inl rfl⟩
  refine ⟨Equiv.swap i l,by rw [Equiv.swap_apply_right,A.win],?_⟩
  intro a ne
  by_cases e : a = i
  · subst a
    right
    rw [Equiv.swap_apply_left]
    exact ⟨A.win,u,ch⟩
  exact Or.inl (Equiv.swap_apply_of_ne_of_ne e ne)

def deploy (P : Board ι) (q : ℕ) (X : ι → Jump.Pick) (x : ι → ℕ) (l : ι)
    (π : Equiv.Perm ι) := give (P.loaded q X x ∘ π) 1 l

def fee (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (x : ι → ℕ)
    (l : ι) (π : Equiv.Perm ι) (b : ι) :=
  if b = l then h + P.offer q t h 1 l else bill q t h X x (π b)

theorem deploy_total (P : Board ι) (q : ℕ) (X : ι → Jump.Pick) (x : ι → ℕ)
    (l : ι) (π : Equiv.Perm ι) :
    supply (P.deploy q X x l π) = supply (P.loaded q X x) + single 1 := by
  rw [deploy,supply_give]
  have e : supply (P.loaded q X x ∘ π) = supply (P.loaded q X x) := by
    funext p
    exact Equiv.sum_comp π (fun a => P.loaded q X x a p)
  rw [e]

theorem upper_price (c : P.allowed q t h i (some true)) (u : X j = some true)
    (g : j ∈ P.G) (x : ι → ℕ) :
    value (P.raised i) (P.loaded q X x j) =
      (bill q t h X x j + P.surplus q t h i) * P.v i 0 := by
  simp [loaded,padded,cargo,lot,flag,u,g,value_add,value_parcel,P.b_val,P.a_val,
    bill,tag,Sweep.price,upper_eq c]
  rw [← P.Rc i]; ring

variable {π : Equiv.Perm ι}
namespace Move
variable (M : P.Move q t h X l π)
include M

theorem item (D : P.Run q t h X n x) :
    P.deploy q X x l π l = single 2 + single 1 := by
  simp [deploy,give,D.original _ M.bare]

theorem exact (H : P.Book q t h X r) (D : P.Run q t h X n x)
    (A : P.Award q t h X i l 1) (a : ι) :
    value (P.raised a) (P.deploy q X x l π a) =
      (P.fee q t h X x l π a + P.surplus q t h a) * P.v a 0 := by
  by_cases e : a = l
  · subst a
    have k : P.v l 0 ≤ P.v l 2 := by simpa [K,le_div_iff₀ (P.pos l 0)] using A.strong
    rw [M.item D,fee,if_pos rfl,value_add,value_single,value_single,
      P.c_val,max_eq_right k,P.b_val,← P.Rc,← P.Kc,offer,Nat.cast_one]
    ring
  rw [deploy,give,if_neg e,Function.comp_apply,fee,if_neg e]
  rcases M.other a e with f|⟨_,u,c⟩
  · rw [f,H.exact_value]
  have y := H.choice (π a)
  rw [u,allowed] at y
  exact upper_price c u y.2.2 x

theorem accurate (H : P.Book q t h X r) (D : P.Run q t h X n x)
    (A : P.Award q t h X i l 1) : P.accurate (P.deploy q X x l π) := by
  intro a p hp
  by_cases e : a = l
  · subst a
    rw [M.item D] at hp
    have k : P.v l 0 ≤ P.v l 2 := by simpa [K,le_div_iff₀ (P.pos l 0)] using A.strong
    rcases H.hit.n.cover p with rfl|rfl|rfl
    · exact P.a_val l
    · rw [P.b_val,big,max_eq_right (P.group l A.inside)]
    · rw [P.c_val,max_eq_right k]
  rw [deploy,give,if_neg e,Function.comp_apply] at hp
  rcases M.other a e with f|⟨_,u,c⟩
  · rw [f] at hp
    exact H.precise x a p hp
  rcases H.hit.n.cover p with rfl|rfl|rfl
  · exact P.a_val a
  · rw [P.b_val,big,max_eq_right (P.group a c.2.2)]
  · by_cases g : π a ∈ P.G <;> simp [loaded,padded,cargo,lot,u,g,parcel] at hp

end Move
end EFX.Board
