import EFX.Ladder
import EFX.Vacancy

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}

def lowerRole (P : Board ι) (X : ι → Jump.Pick) (b : ι) :=
  b ∈ P.G ∧ X b = some false
def margin (P : Board ι) (q : ℕ) (t h : ℝ) (b : ι) :=
  P.surplus q t h b - (q : ℝ)*(P.rho b-1)

structure Peak (P : Board ι) (q : ℕ) (t h : ℝ) (r : ℕ) (m : ℝ) : Prop where
  best : ∀ b, P.mixedBid q t h r b ≤ m
  attained : ∃ b, P.mixedBid q t h r b = m

structure Discount (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (m a : ℝ) : Prop extends P.Event q t h X i j r where
  many : 2 ≤ r
  peak : P.Peak q t h r m
  nonneg : 0 ≤ a
  slack : ∀ b ∈ P.G, X b ≠ some false → a ≤ P.margin q t h b
  limit : ∀ b, ¬ P.lowerRole X b → P.mixedBid q t h r b ≤ m - a

/-- The available standard role is at w. If l ≠ w, the old lower role of
l is given to w at the discounted price. -/
structure GSwitch (P : Board ι) (q : ℕ) (t h : ℝ) (X : ι → Jump.Pick)
    (i j : ι) (r : ℕ) (m a : ℝ) (w l : ι) : Prop
    extends P.Discount q t h X i j r m a where
  group : w ∈ P.G
  out : X w ≠ some false
  route : (l = w ∧ P.mixedBid q t h r l = m-a) ∨
    (P.lowerRole X l ∧ P.mixedBid q t h r l = m ∧ P.margin q t h w = a)

section
omit [DecidableEq ι]

theorem mixed_max (P : Board ι) (q : ℕ) (t h : ℝ) (b : ι) (pos : 1 ≤ r) (le : r ≤ q) :
    P.mixedBid q t h r b ≤ r := by
  have one : (1 : ℝ) ≤ r := by exact_mod_cast pos
  have small : (r : ℝ) ≤ q := by exact_mod_cast le
  have up := mul_le_mul_of_nonneg_left (P.rho_le b) (sub_nonneg.mpr one)
  have cap := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr (P.one_R b))
  unfold mixedBid
  linarith only [up,cap,P.surplusB q t h b]

theorem margin_nn (P : Board ι) (q : ℕ) (t h : ℝ) (b : ι) :
    0 ≤ P.margin q t h b :=
  sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (sub_le_sub_right (P.rho_le b) _)
    (Nat.cast_nonneg q)).trans (P.surplusB q t h b))

theorem bid_in (g : i ∈ P.G) (q : ℕ) (t h : ℝ) (z : ℕ) :
    P.mixedBid q t h z i = (z : ℝ)*P.rho i - P.surplus q t h i := by
  rw [mixedBid,← P.rho_in g]; ring

end

variable {m a : ℝ} {w l : ι}

theorem Discount.mass (H : P.Discount q t h X i j r m a) : m ≤ r := by
  obtain ⟨b,e⟩ := H.peak.attained
  exact e.symm.trans_le (P.mixed_max _ _ _ b H.pos H.bound)

theorem Discount.bidfloor (H : P.Discount q t h X i j r m a) : 1 ≤ m-a :=
  (H.toEvent.pivotB H.pos).trans (H.limit j (fun e => H.outside e.1))

theorem Discount.ladder (H : P.Discount q t h X i j r m a) {d : ι} (g : d ∉ P.G)
    (e : P.mixedBid q t h r d = m-a) : P.Ladder q t h X i j r a (m-a) d := by
  refine ⟨H.toEvent,H.many,g,e,fun b f => H.limit b (fun h => f h.1),H.nonneg,
    by linarith only [H.mass],?_,?_,?_⟩
  · intro b bg
    split
    · linarith only [H.peak.best b]
    · rename_i ne
      simpa using H.limit b (fun e => ne e.2)
  · intro b bg ne
    have t := H.slack b bg ne
    unfold margin at t
    linarith
  · rintro eq ⟨b,bg,xb⟩
    have c := H.choice b
    rw [xb] at c
    have top := H.peak.best b
    rw [bid_in bg,lower_eq c,P.rho_in bg,← eq] at top
    have le := H.mass
    rw [← eq] at le
    linarith

theorem Event.peak (_E : P.Event q t h X i j r) : ∃ m, P.Peak q t h r m := by
  obtain ⟨l,_,top⟩ := Finset.exists_max_image Finset.univ (P.mixedBid q t h r)
    (show Finset.univ.Nonempty from ⟨i,Finset.mem_univ _⟩)
  exact ⟨_,fun b => top b (Finset.mem_univ _),l,rfl⟩

theorem Event.path (E : P.Event q t h X i j r) (many : 2 ≤ r)
    (M : P.Peak q t h r m) :
    (∃ a w l, P.GSwitch q t h X i j r m a w l) ∨
    ∃ a d, P.Ladder q t h X i j r a (m-a) d := by
  classical
  let F := P.Gᶜ
  let G := P.G.filter (fun b => X b ≠ some false)
  have f : F.Nonempty := ⟨j,Finset.mem_compl.mpr E.outside⟩
  have g : G.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨E.inside,by simp [E.winner]⟩⟩
  let b := P.mixedBid q t h r
  let score := fun x => max (b x) (m - P.margin q t h x)
  obtain ⟨d,fd,ft⟩ := Finset.exists_max_image F b f
  obtain ⟨w,gw,gt⟩ := Finset.exists_max_image G score g
  obtain ⟨wg,wx⟩ := Finset.mem_filter.mp gw
  let p := max (b d) (score w)
  let a := m-p
  have pa : m-a = p := by unfold a; ring
  have fmax : b d ≤ p := le_max_left _ _
  have gmax : score w ≤ p := le_max_right _ _
  have over (x : ι) (xg : x ∈ P.G) (nx : X x ≠ some false) :
      b x ≤ p ∧ a ≤ P.margin q t h x := by
    have z := (gt x (Finset.mem_filter.mpr ⟨xg,nx⟩)).trans gmax
    obtain ⟨l,v⟩ := max_le_iff.mp z
    exact ⟨l,by unfold a; linarith⟩
  have pc : p ≤ m := max_le (M.best _) (max_le (M.best _) (sub_le_self _ (P.margin_nn _ _ _ _)))
  have D : P.Discount q t h X i j r m a := by
    refine ⟨E,many,M,sub_nonneg.mpr pc,fun x xg xn => (over x xg xn).2,?_⟩
    intro x n
    rw [pa]
    by_cases xg : x ∈ P.G
    · exact (over x xg (fun e => n ⟨xg,e⟩)).1
    exact (ft x (Finset.mem_compl.mpr xg)).trans fmax
  by_cases low : p ≤ b d
  · exact Or.inr ⟨a,d,D.ladder (Finset.mem_compl.mp fd) ((le_antisymm fmax low).trans pa.symm)⟩
  left
  have rise : b d < p := lt_of_not_ge low
  by_cases hit : ∃ z ∈ G, b z = p
  · obtain ⟨z,zg,ze⟩ := hit
    obtain ⟨z1,z2⟩ := Finset.mem_filter.mp zg
    exact ⟨a,z,z,D,z1,z2,Or.inl ⟨rfl,ze.trans pa.symm⟩⟩
  have miss (z : ι) (zg : z ∈ G) : b z ≠ p := fun e => hit ⟨z,zg,e⟩
  have pay : P.margin q t h w = a := by
    have e : score w = p := (max_eq_right (le_of_not_ge (by
      intro ne
      exact low (max_le le_rfl ne)) : b d ≤ score w)).symm
    have lt := lt_of_le_of_ne (over w wg wx).1 (miss w gw)
    change max (b w) (m-P.margin q t h w) = p at e
    rcases max_choice (b w) (m-P.margin q t h w) with z|z
    · exact (lt.ne (z.symm.trans e)).elim
    unfold a
    linarith only [z.symm.trans e]
  obtain ⟨l,lm⟩ := M.attained
  have gl : l ∈ P.G := by
    by_contra f
    have u := ft l (Finset.mem_compl.mpr f)
    exact (not_lt.mpr (lm.symm.trans_le u)) (rise.trans_le pc)
  have xl : X l = some false := by
    by_contra n
    exact miss l (Finset.mem_filter.mpr ⟨gl,n⟩)
      (le_antisymm (over l gl n).1 (pc.trans_eq lm.symm))
  exact ⟨a,w,l,D,wg,wx,Or.inr ⟨⟨gl,xl⟩,lm,pay⟩⟩

end EFX.Board
