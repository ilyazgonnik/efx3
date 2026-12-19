import EFX.FundedReadyCore
import EFX.SecondSeed

noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r b w z m k l s n : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j d u v : ι}
variable {L : Frame P q t h X i j r a l w b m}
variable {T U V : Finset ι}

namespace Launch
variable (H : Launch L d z s U)
include H

theorem floor_base (g : u ∈ P.G) :
    h + net P q t h X a u ≤ BidFirst.bill P u (H.D.base 0 u) := by
  by_cases c : X u = none
  · simp [D,scheme,post,c,cb_bill,netTitle L.toEvent a c]
  by_cases p : u ∈ U
  · obtain ⟨_,lo,gt⟩ := H.promoted p
    have eq := netG L.toEvent a g c
    rw [rate,if_pos lo] at eq
    simp only [D,scheme,post,if_neg c,if_pos p,ab_bill,flag,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    linarith only [eq,gt]
  simpa [D,scheme,post,c,flag,p,ab_bill] using height_own L.toEvent a g c

theorem pay_G (k : ℕ) (g : u ∈ P.G) :
    h + net P q t h X a u + (k:ℝ)*P.rho u ≤ BidFirst.bill P u (H.D.base k u) := by
  induction k with
  | zero => simpa using H.floor_base g
  | succ k ih =>
    rw [H.step,plus_b,Nat.cast_succ]
    linarith only [ih]

theorem pay_unit (g : u ∈ P.G) (k : ℕ) :
    ((q:ℝ)+k)*P.rho u ≤ BidFirst.bill P u (H.D.base k u) := by
  have fr := L.first_support.floor L.toEvent u
  rw [← P.rho_in g] at fr
  linarith only [fr,H.pay_G k g]

theorem cb_zero (g : u ∈ P.G) : Safe P u (BidFirst.bill P u (H.D.base 0 u)) (cb 0) :=
  cb_safe (by omega) ((L.first_support.title _).trans (H.floor_base g))
    ((L.first_support.one L.toEvent _).trans (H.floor_base g))

theorem safe_active {A : Bundle} (le : n ≤ H.D.fuel) (ha : active h b z n A) (g : u ∈ P.G) :
    Safe P u (BidFirst.bill P u (H.D.base k u)) A := by
  have own : (⌊h⌋₊:ℝ) + net P q t h X a u ≤ BidFirst.bill P u (H.D.base k u) :=
    (add_le_add L.floor le_rfl).trans ((le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (P.rho_pos u).le)).trans (H.pay_G k g))
  have limit (x y : ℕ) (le : (x:ℝ) + y*P.rho u ≤ (⌊h⌋₊:ℝ) + net P q t h X a u + 1) :
      Safe P u (BidFirst.bill P u (H.D.base k u)) (ab x y) := by
    exact ab_safe (fun _ => le.trans (add_le_add own le_rfl)) (le.trans (add_le_add own (rhoG g)))
  have bd := H.capacity
  have pos := H.pos
  have deep := H.depth
  change n ≤ w-U.card-z-s at le
  rcases ha with ⟨y,_,hi,rfl⟩|⟨y,_,hi,rfl⟩|⟨y,hi,rfl⟩
  · apply limit
    rw [Nat.cast_sub L.room]
    have step := mul_le_mul_of_nonneg_right
      (show (y:ℝ)+1 ≤ w by exact_mod_cast (show y+1 ≤ w by omega)) (P.rho_pos u).le
    linarith only [step,L.G g,rhoG g]
  · apply limit
    have step := mul_le_mul_of_nonneg_right
      (show (y:ℝ)+b+1 ≤ w by exact_mod_cast (show y+b+1 ≤ w by omega)) (P.rho_pos u).le
    linarith only [step,L.G g,rhoG g,le_mul_of_one_le_right (Nat.cast_nonneg b (α:=ℝ)) (rhoG g)]
  apply limit
  rw [Nat.cast_succ]
  have step := mul_le_mul_of_nonneg_right
    (show (y:ℝ)+b+2 ≤ w by exact_mod_cast (show y+b+2 ≤ w by omega)) (P.rho_pos u).le
  linarith only [step,L.G g,rhoG g,le_mul_of_one_le_right (Nat.cast_nonneg b (α:=ℝ)) (rhoG g)]


theorem proper_output (g : v ∈ P.G) (n : X v ≠ none) :
    bcount P q X v + flag U v ≤ q+1 := by
  by_cases p : v ∈ U
  · rw [CrossG.count_low g (H.promoted p).2.1,flag,if_pos p]
  rw [flag,if_neg p,add_zero]
  exact (b_bounds g n _).2

theorem bound_F (time : k*P.G.card < H.D.fuel) (f : u ∉ P.G)
    (g : v ∈ P.G) (n : X v ≠ none) {e : ℕ} (room : e ≤ k+1) :
    Safe P u (base P q t h u) (H.D.base e v) := by
  have depth := double_depth L H.sel H.capZ
  have lim := H.space time g n
  have low := bare_cap L depth lim f (H.proper_output g n)
  change Safe P u _ (post P q t h X a U e v)
  rw [post,if_neg n]
  apply ordinary_safe_extra f _ room
  by_cases p : v ∈ U
  · rw [if_pos p,Nat.cast_zero,zero_add]
    exact low
  rw [if_neg p,flag,if_neg p,add_zero]
  by_cases pos : 0 < height P q t h X a v
  · by_cases l : X v = some false
    · exact ordinary_cap L depth lim f g n pos (H.discount v g l p)
    have a1 := height_min g n pos
    rw [rate,if_neg l] at a1
    have smaller : height P q t h X a v + q < ⌊h⌋₊ + 1 := by
      have e : (height P q t h X a v:ℝ) + q < (⌊h⌋₊:ℝ) + 1 := by
        linarith only [a1,L.toEvent.premium,Nat.lt_floor_add_one h]
      exact_mod_cast e
    have len : (height P q t h X a v:ℝ)+q ≤ (⌊h⌋₊:ℝ) :=
      by exact_mod_cast (Nat.le_of_lt_succ smaller)
    have cap := mul_le_mul_of_nonneg_right
      (show (bcount P q X v:ℝ) ≤ q+1 by exact_mod_cast (b_bounds g n q).2) (P.rho_pos u).le
    linarith only [guard8 L depth lim f,len,cap,rhoF f,Nat.cast_nonneg b (α:=ℝ),
      Nat.cast_nonneg m (α:=ℝ)]
  rw [Nat.eq_zero_of_not_pos pos,Nat.cast_zero,zero_add]
  simpa [flag,p] using low

theorem title_base (k : ℕ) (c : X v = none) : H.D.base k v = cb k := by
  simp [D,scheme,post,c]

theorem pay_C (g : u ∈ P.G) (k : ℕ) :
    Safe P u (BidFirst.bill P u (H.D.base k u)) (cb (k+1)) := by
  rw [← cb_step]
  apply cb_append
  · linarith only [L.first_support.title u,H.pay_G k g]
  exact (mul_le_mul_of_nonneg_right
    (show (k:ℝ)+1 ≤ (q:ℝ)+k by linarith only [L.toEvent.book.one])
    (P.rho_pos u).le).trans (H.pay_unit g k)

theorem inside_base (g : u ∈ P.G) (gv : v ∈ P.G) :
    Safe P u (BidFirst.bill P u (H.D.base k u)) (H.D.base k v) := by
  by_cases c : X v = none
  · rw [H.title_base k c]
    cases k with
    | zero => exact H.cb_zero g
    | succ k =>
      exact (H.pay_C g k).mono (by rw [H.step,plus_b]; exact le_add_of_nonneg_right (P.rho_pos u).le)
  induction k with
  | zero =>
    change Safe P u _ (post P q t h X a U 0 v)
    rw [post,if_neg c,add_zero]
    by_cases p : v ∈ U
    · rw [if_pos p,flag,if_pos p,CrossG.count_low gv (H.promoted p).2.1]
      apply ab_safe (by omega)
      have p0 := H.pay_unit g 0
      push_cast at p0 ⊢
      linarith only [p0]
    rw [if_neg p,flag,if_neg p,add_zero]
    exact (ordinary_safe L.toEvent L.first_support u gv c).mono (H.floor_base g)
  | succ k ih =>
    have has : 0 < H.D.base k v 1 := by
      simp only [D,scheme,post,if_neg c,ab,BidFirst.labels.snd]
      have := (b_bounds gv c q).1
      have := L.toEvent.book.depth
      omega
    rw [H.step k u,H.step k v,plus_b]
    exact Flow.common _ has ih

theorem launch_G (v : ι) (g : v ∈ P.G) (u : ι) :
    Safe P u (if u ∈ P.G then BidFirst.bill P u (H.D.base 0 u) else base P q t h u)
      (H.D.base 0 v) := by
  by_cases gu : u ∈ P.G
  · rw [if_pos gu]; exact H.inside_base gu g
  rw [if_neg gu]
  by_cases c : X v = none
  · rw [H.title_base _ c]
    have f := weak_title L u
    rw [Frame.low,if_neg gu,netF _ _ _ _ _ gu] at f
    exact f
  exact H.bound_F (k := 0) (by simpa using H.positive) gu g c (by omega)


theorem bare_shape (p : v ∈ H.T) (nc : X v ≠ none) (k : ℕ) :
    h ≤ q+t ∧ H.D.base k v = ab 0 (q+1+k) := by
  obtain ⟨gv,out⟩ := Finset.mem_sdiff.mp p
  change _ ∧ post P q t h X a U k v = _
  rw [post,if_neg nc]
  by_cases mem : v ∈ U
  · rw [if_pos mem,flag,if_pos mem,CrossG.count_low gv (H.promoted mem).2.1]
    exact ⟨H.bare ⟨v,mem⟩,rfl⟩
  have hz : height P q t h X a v = 0 := by
    apply Nat.eq_zero_of_not_pos
    exact fun pos => out (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨gv,pos⟩,mem⟩)
  have upper : X v = some true := by
    rcases e : X v with _|(_|_)
    · exact (nc e).elim
    · rw [CrossG.height_low gv e] at hz
      exact (Nat.ne_of_gt (Nat.ceil_pos.mpr (by linarith only [H.high] :
        0 < h-((q:ℝ)-a))) hz).elim
    rfl
  have ge : h ≤ q+t := by
    by_contra! small
    have pos : 0 < height P q t h X a v := by
      rw [height,if_pos ⟨gv,nc⟩,rate,if_neg (by simp [upper])]
      exact Nat.ceil_pos.mpr (sub_pos.mpr small)
    omega
  exact ⟨ge,by simp [hz,mem,bcount,Jump.b,upper,gv,flag]⟩

theorem pays_next (bare : h ≤ q+t) (tit : P.G ∩ owners X ⊆ V)
    (g : u ∈ P.G) (k : ℕ) :
    ((q:ℝ)+1+k)*P.rho u ≤ BidFirst.bill P u (addB (H.D.base k) V u) := by
  by_cases c : X u = none
  · have p := tit (Finset.mem_inter.mpr ⟨g,(mem_owners X u).mpr c⟩)
    rw [addB,if_pos p,plus_b]
    linarith only [H.pay_unit g k]
  refine le_trans ?_ (step_bill (H.D.base k) V u)
  change _ ≤ BidFirst.bill P u (post P q t h X a U k u)
  rw [post,if_neg c,ab_bill]
  by_cases p : u ∈ U
  · rw [if_pos p,flag,if_pos p,CrossG.count_low g (H.promoted p).2.1]
    push_cast
    linarith
  rw [if_neg p,flag,if_neg p,add_zero]
  rcases e : X u with _|(_|_)
  · exact (c e).elim
  · rw [CrossG.height_low g e,CrossG.count_low g e,Nat.cast_add]
    linarith only [H.ready bare u g e p]
  have count : bcount P q X u = q+1 := by simp [bcount,Jump.b,e,g]
  rw [count,Nat.cast_add,Nat.cast_succ]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem cover (time : k*P.G.card < H.D.fuel) (sub : V ⊆ H.T)
    (firstC : V ⊆ P.G ∩ owners X ∨ P.G ∩ owners X ⊆ V) :
    CoverG P H.D q t h k V := by
  refine ⟨sub.trans Finset.sdiff_subset,?_,?_⟩
  · intro u g v gv
    have up := step_bill (P := P) (H.D.base k) V u
    change Safe P u _ (if v ∈ V then H.D.base k v + single 1 else H.D.base k v)
    by_cases mem : v ∈ V
    · rw [if_pos mem]
      by_cases c : X v = none
      · rw [H.title_base k c,cb_step]
        exact (H.pay_C g k).mono up
      have tit := firstC.resolve_left (fun s => c ((mem_owners X v).mp (Finset.mem_inter.mp (s mem)).2))
      obtain ⟨bare,shape⟩ := H.bare_shape (sub mem) c k
      rw [shape,ab_step]
      apply ab_safe (by omega)
      push_cast
      linarith only [H.pays_next bare tit g k]
    rw [if_neg mem]
    exact (H.inside_base g gv).mono up
  intro u f v g
  by_cases c : X v = none
  · exact Or.inl (H.title_base k c)
  exact Or.inr (Or.inl (H.bound_F time f g c le_rfl))


theorem rules : Rules P H.D := by
  have gp : 0 < P.G.card := Finset.card_pos.mpr ⟨i,L.toEvent.inside⟩
  refine ⟨⟨j,Finset.mem_compl.mpr L.toEvent.outside⟩,⟨i,L.toEvent.inside⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 0+(w-U.card-z-s) ≤ q
    have := L.width
    omega
  · intro u _
    exact le_trans (show (q:ℝ) ≤ base P q t h u from
      le_add_of_le_of_nonneg L.floorR (P.surplus_nn _ _ _ _)) (le_max_left _ _)
  · intro k p time u g
    have ok := H.pay_G k g
    have inc := mul_nonneg (Nat.cast_nonneg k (α:=ℝ)) (P.rho_pos u).le
    have pay := L.first_support.floor L.toEvent u
    rw [← P.rho_in g] at pay
    change (q : ℝ)*P.rho u ≤ _ ∧ _
    exact ⟨by linarith only [pay,ok,inc],by linarith only [ok,L.first_support.title u]⟩
  · intro A
    simp only [D,scheme,weight,Pi.add_apply,single]
    simp
    split <;> omega
  · intro p n le A ha
    change active h b z p A at ha
    change active h b z n A
    rcases ha with ⟨y,lo,hi,rfl⟩|⟨y,lo,hi,rfl⟩|⟨y,hi,rfl⟩
    · exact Or.inl ⟨y,lo,by omega,rfl⟩
    · exact Or.inr (Or.inl ⟨y,lo,by omega,rfl⟩)
    exact Or.inr (Or.inr ⟨y,by omega,rfl⟩)
  · intro k p time lt A ha
    change active h b z p A at ha
    suffices e : A 2 = 0 ∧ active h b z (p+1) (A + single 1) from
      ⟨e.1,e.2,fun u g => H.safe_active lt e.2 g⟩
    rcases ha with ⟨y,lo,hi,rfl⟩|⟨y,lo,hi,rfl⟩|⟨y,hi,rfl⟩
    · exact ⟨BidFirst.labels.thd _ _ _,Or.inl ⟨y+1,by omega,by omega,ab_step _ _⟩⟩
    · exact ⟨BidFirst.labels.thd _ _ _,Or.inr (Or.inl ⟨y+1,by omega,by omega,ab_step _ _⟩)⟩
    exact ⟨BidFirst.labels.thd _ _ _,Or.inr (Or.inr ⟨y+1,by omega,ab_step _ _⟩)⟩
  · exact fun k u _ => H.step k u
  intro k p time left v g
  by_cases c : X v = none
  · exact Or.inl (H.title_base k c)
  have spent : k*P.G.card ≤ p := time.spent
  have lt : k*P.G.card < H.D.fuel := by omega
  right
  intro u f
  exact Or.inl ((H.bound_F lt f g c le_rfl).mono (le_max_left _ _))

end Launch
end EFX.Board.Selection.Last
