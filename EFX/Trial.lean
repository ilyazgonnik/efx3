import EFX.MenuPrice

/-!
The two neighboring depths are complementary. If the surcharge would
force a negative ordinary premium in the larger upper cohort, it gives
an admissible starting set for the smaller cohort of the other trial.
-/
noncomputable section
namespace EFX.Quota
variable {ι : Type} [DecidableEq ι]
variable {G S T U V : Finset ι} {e k : ℕ} {R D : ι → ℝ} {p y : ℝ}

def positive (G : Finset ι) (D : ι → ℝ) := G.filter fun i => 0 < D i

def Entry (G : Finset ι) (R D : ι → ℝ) (e k : ℕ) :=
  ∃ U : Finset ι, U.card = e ∧ Top G (gain R D) U ∧ (positive G D \ U).card ≤ k

def Trial (G : Finset ι) (R D : ι → ℝ) (e k : ℕ) :=
  ∃ (p y : ℝ) (U T : Finset ι), U.card = e ∧ T.card = k ∧
    Priced G R D U T p y ∧ 1 ≤ p ∧ 0 ≤ p-y

theorem broad (D R : ι → ℝ) (cap : e ≤ G.card) (h : G.card ≤ e+k) :
    Entry G R D e k := by
  obtain ⟨V,hv,T⟩ := choose G (gain R D) cap
  have sub : positive G D \ V ⊆ G \ V := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp a).1,b⟩
  refine ⟨V,hv,T,le_trans (Finset.card_le_card sub) ?_⟩
  rw [Finset.card_sdiff_of_subset T.sub]
  omega

theorem large_inside (w : ι → ℝ) (vg : V ⊆ G) (bg : T ⊆ V) (large : ∀ i ∈ T, p ≤ w i)
    (small : ∀ i ∈ G, i ∉ V → w i ≤ p) :
    ∃ U : Finset ι, U.card = T.card ∧ U ⊆ V ∧ Top G w U := by
  obtain ⟨U,cu,t⟩ := choose V w (Finset.card_le_card bg)
  refine ⟨U,cu,t.sub,fun _ h => vg (t.sub h),?_⟩
  intro i hi j jg jo
  by_cases mem : j ∈ V
  · exact t.best i hi j mem jo
  apply le_trans (small j jg mem)
  by_cases sub : T ⊆ U
  · have eq := Finset.eq_of_subset_of_card_le sub cu.le
    exact large i (eq.symm ▸ hi)
  obtain ⟨x,hx,xo⟩ := Finset.not_subset.mp sub
  exact (large x hx).trans (t.best i hi x (bg hx) xo)

theorem Priced.one_price (Q : Priced G R D U S p y) (one : ∀ i ∈ G, 1 ≤ R i)
    (room : U.card < G.card) : 1 ≤ p := by
  obtain ⟨i,hg,hu⟩ := Finset.not_subset.mp
    (show ¬ G ⊆ U from fun h => (not_le.mpr room) (Finset.card_le_card h))
  exact (one i hg).trans ((le_max_left _ _).trans (Q.lower i hg hu))

/-- If the premium of the complementary role is negative, return to the
original trial. The new upper set is chosen wholly within the old one. -/
theorem back (Q : Priced G R (fun i => R i - D i) V T p y)
    (one : ∀ i ∈ G, 1 ≤ R i) (cv : V.card = e + k) (ct : T.card + k = G.card)
    (neg : p < y) : Entry G R D e k := by
  have low (i) (ig : i ∈ G) (iv : i ∉ V) : D i < 0 ∧ i ∈ T := by
    have r := Q.lower i ig iv
    have b : R i ≤ p := le_trans (le_max_left _ _) r
    have a : R i - max 0 (R i-D i) + y ≤ p := le_trans (le_max_right _ _) r
    have d : R i - D i > 0 := by
      by_contra! h
      rw [max_eq_left h] at a
      linarith only [a,neg,one i ig]
    rw [max_eq_right d.le] at a
    refine ⟨by linarith,?_⟩
    by_contra h
    have le := Q.accept.leave i ig h
    rw [cost,if_neg iv] at le
    linarith
  have sub : G \ T ⊆ V := by
    intro i hi
    obtain ⟨ig,nt⟩ := Finset.mem_sdiff.mp hi
    exact Classical.byContradiction (fun nv => nt (low i ig nv).2)
  have mk : (G \ T).card = k := by
    rw [Finset.card_sdiff_of_subset Q.accept.sub]
    omega
  have ce : (V ∩ T).card = e := by
    have diff : V \ T = G \ T := by
      ext i
      exact ⟨fun h => Finset.mem_sdiff.mpr
        ⟨Q.inside (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩,
        fun h => Finset.mem_sdiff.mpr ⟨sub h,(Finset.mem_sdiff.mp h).2⟩⟩
    have c := Finset.card_sdiff_add_card_inter V T
    rw [diff,mk] at c
    omega
  have large (i) (hi : i ∈ V ∩ T) : p ≤ gain R D i := by
    obtain ⟨iv,it⟩ := Finset.mem_inter.mp hi
    have a := Q.accept.take i it
    rw [cost,if_pos iv] at a
    have b := Q.upper i iv
    have le : R i - max 0 (R i-D i) + y ≤ R i := by
      linarith only [a,le_max_right 0 (R i - D i)]
    simp only [bid,gain,max_eq_left le] at b
    unfold gain
    rcases le_total 0 (D i) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have small (i) (ig : i ∈ G) (iv : i ∉ V) : gain R D i ≤ p :=
    le_trans (sub_le_self _ (le_max_left _ _))
      (le_trans (le_max_left _ _) (Q.lower i ig iv))
  obtain ⟨U,cu,su,top⟩ := large_inside (gain R D) Q.inside
    (fun _ h => (Finset.mem_inter.mp h).1) large small
  have inc : positive G D \ U ⊆ V \ U := by
    intro i hi
    obtain ⟨mem,nu⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨ig,pos⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_sdiff.mpr ⟨Classical.byContradiction
      (fun nv => (not_lt.mpr (low i ig nv).1.le) pos),nu⟩
  refine ⟨U,cu.trans ce,top,(Finset.card_le_card inc).trans ?_⟩
  rw [Finset.card_sdiff_of_subset su]
  omega

variable [Fintype ι] [Nonempty ι]

theorem Entry.prices (H : Entry G R D e k) (room : e < G.card)
    (ok : S ⊆ G) (size : S.card = k) (eligible : ∀ i ∈ S, 0 ≤ D i) :
    ∃ (p y : ℝ) (U T : Finset ι), U.card = e ∧ T.card = k ∧ Priced G R D U T p y := by
  obtain ⟨V,cv,v,b⟩ := H
  let L := G.filter fun i => 0 ≤ D i
  have lt' : positive G D \ V ⊆ L := by
    intro i hi
    obtain ⟨ig,d⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1
    exact Finset.mem_filter.mpr ⟨ig,d.le⟩
  have l : S ⊆ L := fun i h => Finset.mem_filter.mpr ⟨ok h,eligible i h⟩
  obtain ⟨T,lo,hi,c⟩ := Finset.exists_subsuperset_card_eq lt' b
    (size.ge.trans (Finset.card_le_card l))
  have a : T ⊆ G := fun _ h => (Finset.mem_filter.mp (hi h)).1
  have d : ∀ i ∈ T, 0 ≤ D i := fun _ h => (Finset.mem_filter.mp (hi h)).2
  have lower (i) (g : i ∈ G) (iv : i ∉ V) (it : i ∉ T) : D i ≤ 0 :=
    le_of_not_gt fun h => it (lo (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨g,h⟩,iv⟩))
  obtain ⟨y,U,Z,hy,cu,u,cz,f⟩ := surcharge room.le c a d v cv.le lower
  obtain ⟨p,pay⟩ := price_exists u f hy (cu.trans_lt room)
  exact ⟨p,y,U,Z,cu,cz,pay⟩

theorem neighboring (R D : ι → ℝ) (one : ∀ i ∈ G, 1 ≤ R i) (sub : S ⊆ G)
    (strong : ∀ i ∈ S, 0 ≤ D i) (weak : ∀ i ∈ G, i ∉ S → D i ≤ R i)
    (room : e + S.card < G.card) :
    Trial G R D e S.card ∨ Trial G R (fun i => R i - D i) (e + S.card) (G \ S).card := by
  by_cases a : Entry G R D e S.card
  · obtain ⟨p,y,U,T,c,d,Q⟩ := a.prices (by omega) sub rfl strong
    have b := Q.lower_bound one (by omega)
    exact Or.inl ⟨p,y,U,T,c,d,Q,by linarith [Q.sign],by linarith⟩
  have s := Finset.card_le_card sub
  have k := Finset.card_sdiff_of_subset sub
  have b := broad (fun i => R i - D i) R room.le
    (show G.card ≤ e + S.card + (G \ S).card by omega)
  obtain ⟨p,y,U,T,c,d,Q⟩ := b.prices room Finset.sdiff_subset rfl (by
    intro i h
    obtain ⟨g,m⟩ := Finset.mem_sdiff.mp h
    exact sub_nonneg.mpr (weak i g m))
  refine Or.inr ⟨p,y,U,T,c,d,Q,Q.one_price one (by omega),?_⟩
  exact sub_nonneg.mpr (le_of_not_gt (fun neg => a (back Q one c (by omega) neg)))

end EFX.Quota
