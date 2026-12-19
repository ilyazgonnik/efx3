import EFX.Entry

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a p : ℝ} {w l d : ι}

namespace RoundFill

/-- A standard slot, a C transferred to j, or an extra upper transferred to i. -/
def Regular (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (b : ι) (s : Slot) :=
  s = P.entries q t h X b ∨
    (X b = some false ∧ b ∉ P.G ∧ s = ⟨single 2,h⟩) ∨
    (X b = none ∧ b ∈ P.G ∧ s = ⟨parcel (q+1) 1,(q : ℝ)+t⟩)

structure Scheme (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick) (r : ℕ) (m : ℝ)
    (w : ι) (T : ι → Slot) : Prop where
  special : T w = bareMixed r m
  stable : ∀ b, b ≠ w → P.Supported q t h b (T b)
  reg : ∀ b, b ≠ w → Regular P q t h X b (T b)
  A : ledger q T 0 = P.threshold q X m
  B : ledger q T 1 = P.s 1
  C : ledger q T 2 = P.s 2

theorem scheme (E : P.Event q t h X i j r) (many : 2 ≤ r) (out : ¬ P.lowerRole X w) (m : ℝ) :
    ∃ T, Scheme P q t h X r m w T := by
  let W := P.entries q t h X
  let H := E.book
  obtain ⟨a,b,c⟩ := H.inventory
  change ledger q W 0 = _ at a
  change ledger q W 1 + r = _ at b
  change ledger q W 2 = _ at c
  have count : q*((P.Gᶜ \ owners X).card-1)+q = q*(P.Gᶜ \ owners X).card := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Finset.card_pos.mpr H.openF)]
  by_cases easy : w ∉ P.G ∧ X w ≠ none
  · obtain ⟨f,n⟩ := easy
    let T := Function.update W w (bareMixed r m)
    have normal (x : ι) (ne : x ≠ w) : T x = W x := Function.update_of_ne ne _ _
    have old : W w = ⟨0,0⟩ := by
      obtain ⟨z,e⟩ := Option.ne_none_iff_exists'.mp n
      simp [W,entries,e,standard,f]
    have stock := ledger_change q W w (bareMixed r m)
    rw [old,load_out] at stock
    have e (p : Good) : ledger q T p + parcel q 0 p =
        ledger q W p + (bareMixed r m).load q p := congrFun stock p
    have s := e 0
    have u := e 1
    have v := e 2
    simp [bareMixed,Slot.load,parcel,a] at s u v
    refine ⟨T,Function.update_self _ _ _,?_,fun x ne => Or.inl (normal x ne),
      ?_,u.trans b,v.trans c⟩
    · intro x ne; rw [normal x ne]; exact H.entry_ok x
    unfold threshold
    omega
  have avail : ∃ Y, P.Vacant q t h X j w r Y := by
    by_cases g : w ∈ P.G
    · have v := E.vacant g many
      rw [useCount,if_neg (fun e => out ⟨g,e⟩)] at v
      exact v
    have cl : X w = none := Classical.byContradiction fun ne => easy ⟨g,ne⟩
    refine ⟨W,fun x _ => H.entry_ok x,fun _ _ => Or.inl rfl,?_,?_,a,b,c⟩
    · simp [W,entries,E.ordinary,standard,E.outside]
    simp [W,entries,cl,standard]
  obtain ⟨Y,L⟩ := avail
  let C : Slot := ⟨single 2,h⟩
  let T := twice Y w (bareMixed r m) j C
  have jw : j ≠ w := by
    rintro rfl
    exact easy ⟨E.outside,by simp [E.ordinary]⟩
  have wc : T w = bareMixed r m := by simp [T,twice,Ne.symm jw]
  have jc : T j = C := by simp [T,twice]
  have fixed (x : ι) (nw : x ≠ w) (nj : x ≠ j) : T x = Y x := by simp [T,twice,nj,nw]
  have support (x : ι) (nw : x ≠ w) : P.Supported q t h x (T x) := by
    by_cases nj : x = j
    · subst x; rw [jc]; exact E.pivotC
    rw [fixed x nw nj]; exact L.stable x nw
  have good (x : ι) (nw : x ≠ w) : Regular P q t h X x (T x) := by
    by_cases nj : x = j
    · subst x; exact Or.inr (Or.inl ⟨E.ordinary,E.outside,jc⟩)
    rw [fixed x nw nj]
    rcases L.source x nw with h|h
    · exact Or.inl h
    exact Or.inr (Or.inr h)
  have sum := ledger_pair q Y (bareMixed r m) C jw
  rw [L.empty,L.title,load_out,load_title H.base_le] at sum
  have eq (p : Good) :
      ledger q T p + single 2 p + parcel q 0 p =
      ledger q Y p + (bareMixed r m).load q p + single 2 p := congrFun sum p
  have e := eq 0
  have f := eq 1
  have u := eq 2
  simp [bareMixed,Slot.load,parcel,single,L.A] at e f u
  refine ⟨T,wc,support,good,?_,f.trans L.B,u.trans L.C⟩
  unfold threshold
  omega

variable {s : Slot} {b : ι}

theorem Regular.basic (R : Regular P q t h X b s) (low : P.lowerRole X b) :
    s = ⟨parcel q 1,q⟩ := by
  rcases R with e|⟨_,f,_⟩|⟨n,_,_⟩
  · simp [e,entries,low.2,standard,low.1]
  · exact (f low.1).elim
  rw [low.2] at n; contradiction

theorem Regular.grid (R : Regular P q t h X b s) (f : b ∉ P.G) : s.cost = 0 ∨ s.cost = h := by
  rcases R with e|⟨_,_,e⟩|⟨_,g,_⟩
  · cases u : X b <;> simp [e,entries,u,standard,f]
  · rw [e]; exact Or.inr rfl
  exact (f g).elim

theorem Regular.shape (R : Regular P q t h X b s) :
    s.goods = single 2 ∨ ∃ z : ℕ, z ≤ q+1 ∧ s.goods = parcel z 1 := by
  rcases R with e|⟨_,_,e⟩|⟨_,_,e⟩
  · rw [e,entries]
    cases u : X b with
    | none => exact Or.inl rfl
    | some v =>
      right
      by_cases g : b ∈ P.G
      · cases v
        · exact ⟨q,Nat.le_succ _,by simp [standard,g]⟩
        exact ⟨q+1,le_rfl,by simp [standard,g]⟩
      exact ⟨0,Nat.zero_le _,by simp [standard,g]⟩
  · rw [e]; exact Or.inl rfl
  rw [e]; exact Or.inr ⟨q+1,le_rfl,rfl⟩

end RoundFill
end EFX.Board
