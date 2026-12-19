import EFX.NonpositiveData

noncomputable section
namespace EFX.Board.Selection
open BidFirst Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r l z x : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v : ι}
variable {A B : Finset ι}

namespace Nonpositive

theorem floors (M : Mode P q t h X i j r a) (above : (q:ℝ)+1 < h) (u : ι) :
    h+net P q t h X a u ≤ BidFirst.bill P u (seed P q t h X a u) ∧
      ((q:ℝ)+1)*P.R u ≤ BidFirst.bill P u (seed P q t h X a u) := by
  by_cases g : u ∈ P.G
  swap
  · have lower : h+net P q t h X a u ≤ BidFirst.bill P u (seed P q t h X a u) := by
      by_cases c : X u = none
      · simp [seed,c,netTitle M.toEvent a c,cb_bill,flag,g]
      have inactive : u ∉ promote P q h X a :=
        fun e => g (oldLower_sub P X (promote_sub _ _ _ _ _ e))
      rw [seed,if_neg c,if_neg inactive,if_neg g,ab_bill,netOrd M.toEvent a g c]
      simpa using Nat.le_ceil h
    refine ⟨lower,le_trans ?_ lower⟩
    rw [P.outside g,mul_one]
    linarith only [above,M.support.nn u]
  have floor := M.support.floor M.toEvent u
  rw [← P.rho_in g] at floor ⊢
  by_cases c : X u = none
  · rw [seed,if_pos c,cb_bill,flag,if_pos g,Nat.cast_one,one_mul]
    constructor <;> linarith only [floor,netTitle M.toEvent a c,P.rho_pos u]
  by_cases active : u ∈ promote P q h X a
  · obtain ⟨low,gt⟩ := Finset.mem_filter.mp active
    have base := netG M.toEvent a g c
    have eq := (Finset.mem_filter.mp low).2
    rw [CrossG.count_low g eq,rate,if_pos eq] at base
    rw [seed,if_neg c,if_pos active,ab_bill,Nat.cast_zero,zero_add,Nat.cast_succ]
    exact ⟨by linarith only [base,gt],le_rfl⟩
  rw [seed,if_neg c,if_neg active,if_pos g,ab_bill]
  refine ⟨height_own M.toEvent a g c,?_⟩
  cases e : X u with
  | none => exact (c e).elim
  | some y =>
    cases y
    · have mem : u ∈ Excess.keepLow P q h X a :=
        Finset.mem_sdiff.mpr ⟨(CrossG.low_iff g).mpr e,active⟩
      rw [CrossG.count_low g e,CrossG.height_low g e]
      linarith only [Excess.keep_ready mem]
    rw [CrossG.count_up g e,Nat.cast_succ]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem seed_safe (M : Mode P q t h X i j r a) (u v : ι) :
    Safe P u (h+net P q t h X a u) (seed P q t h X a v) := by
  unfold seed
  by_cases c : X v = none
  · rw [if_pos c]
    exact cb_safe (flag_le _ _) (M.support.title _) (M.support.one M.toEvent _)
  rw [if_neg c]
  by_cases pos : v ∈ promote P q h X a
  · rw [if_pos pos]
    apply ab_safe (by simp)
    rw [Nat.cast_zero,zero_add,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (le_trans (mul_le_mul_of_nonneg_left (P.rho_le u) (Nat.cast_nonneg _))
      (M.support.floor M.toEvent _)) le_rfl
  rw [if_neg pos]
  by_cases g : v ∈ P.G
  · rw [if_pos g]
    exact ordinary_safe M.toEvent M.support u g c
  rw [if_neg g]
  apply a_safe
  have hn := Nat.ceil_lt_add_one (zero_le_one.trans (P.unit.trans M.toEvent.floor))
  linarith only [hn,M.support.nn u]

theorem eligible (M : Mode P q t h X i j r a) (bare : h ≤ (q:ℝ)+t)
    (mem : v ∈ positions P q h X a) :
    seed P q t h X a v = cb 0 ∨ seed P q t h X a v = ab 0 (q+1) := by
  rcases Finset.mem_union.mp mem with first|second
  · obtain ⟨fi,o⟩ := Finset.mem_inter.mp first
    left
    simp [seed,(mem_owners X v).mp o,flag,Finset.mem_compl.mp fi]
  right
  rcases Finset.mem_union.mp second with up|pr
  · have hi := (mem_uppers X v).mp up
    have choice := M.choice v
    rw [hi,allowed] at choice
    have g := choice.2.2
    simp [seed,hi,g,CrossG.height_up bare g hi,CrossG.count_up g hi]
  have low := (Finset.mem_filter.mp (promote_sub _ _ _ _ _ pr)).2
  simp [seed,low,pr]

theorem bigger (Y : Allocation ι) (A B : Finset ι) (u : ι) :
    BidFirst.bill P u (Y u) ≤ BidFirst.bill P u (pad Y A B u) := by
  simp only [pad,BidFirst.bill,Pi.add_apply,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,
    Nat.cast_add,add_zero]
  linarith only [Nat.cast_nonneg (α:=ℝ) (flag A u),mul_nonneg
    (Nat.cast_nonneg (α:=ℝ) (flag B u)) (P.rho_pos u).le]

omit [DecidableEq ι] in
theorem upper_safe {k : ℕ} {L : ℝ} (plus : ((q:ℝ)+1)*P.R u ≤ L)
    (one : k ≤ 1) (extra : x + k ≤ 1) :
    Safe P u L (ab x (q+1+k)) := by
  have cap := (mul_le_mul_of_nonneg_left (P.rho_le u)
    (show (0:ℝ) ≤ q+1 by positivity)).trans plus
  apply ab_safe
  · intro xpos
    rw [show x = 1 by omega,show k = 0 by omega,Nat.add_zero,Nat.cast_one,Nat.cast_succ]
    linarith only [cap]
  rw [Nat.cast_add,Nat.cast_succ]
  by_cases pos : x = 0
  · rw [pos,Nat.cast_zero]
    have e : (k:ℝ) ≤ 1 := by exact_mod_cast one
    linarith only [cap,mul_le_of_le_one_left (P.rho_pos u).le e]
  rw [show x = 1 by omega,show k = 0 by omega,Nat.cast_one,Nat.cast_zero]
  have pay := (mul_le_mul_of_nonneg_left (P.rho_le u) (Nat.cast_nonneg q (α:=ℝ)))
  linarith only [pay,P.one_R u,plus]

omit [Fintype ι] in
theorem pure_bonus (A B : Finset ι) (dis : Disjoint A B) (u : ι) :
    flag A u + flag B u ≤ 1 := by
  by_cases f : u ∈ A
  · simp [flag,f,Finset.disjoint_left.mp dis f]
  rw [flag,if_neg f,zero_add]
  exact flag_le _ _

theorem safe (M : Mode P q t h X i j r a) (above : (q:ℝ)+1 < h) (bare : h ≤ (q:ℝ)+t)
    (sub : A ⊆ positions P q h X a) (subB : B ⊆ positions P q h X a) (dis : Disjoint A B)
    (u v : ι) : Safe P u (BidFirst.bill P u (pad (seed P q t h X a) A B u))
      (pad (seed P q t h X a) A B v) := by
  refine Safe.mono ?_ (bigger _ _ _ _)
  have pb := pure_bonus A B dis v
  have floor := (floors M above u)
  by_cases m : v ∈ positions P q h X a
  swap
  · have z : v ∉ A := fun h => m (sub h)
    have y : v ∉ B := fun h => m (subB h)
    have eq : pad (seed P q t h X a) A B v = seed P q t h X a v := by
      funext g
      rcases BidFirst.labels.cover g with rfl|rfl|rfl <;>
        simp [pad,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,flag,z,y]
    rw [eq]
    exact (seed_safe M u v).mono floor.1
  rcases eligible M bare m with title|upper
  · have le := (M.support.one M.toEvent u).trans floor.1
    have k := (M.support.title u).trans floor.1
    by_cases ha : flag A v = 0
    · have eq : pad (seed P q t h X a) A B v = cb (flag B v) := by
        funext g
        rcases BidFirst.labels.cover g with rfl|rfl|rfl <;>
          simp [pad,title,cb,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd,ha]
      rw [eq]
      exact cb_safe (flag_le _ _) k le
    have eq : pad (seed P q t h X a) A B v = triple 0 1 2 1 0 1 := by
      funext g
      rcases BidFirst.labels.cover g with rfl|rfl|rfl <;>
        simp [pad,title,cb,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd] <;> omega
    rw [eq]
    exact ac_safe ((P.one_R u).trans le) k
  have eq : pad (seed P q t h X a) A B v = ab (flag A v) (q+1+flag B v) := by
    funext g
    rcases BidFirst.labels.cover g with rfl|rfl|rfl <;>
      simp [pad,upper,ab,BidFirst.labels.fst,BidFirst.labels.snd,BidFirst.labels.thd]
  rw [eq]
  exact upper_safe floor.2 (flag_le _ _) pb

end Nonpositive

theorem replacement_nonpositive (M : Mode P q t h X i j r a)
    (_high : (q:ℝ)+1 ≤ h+a) (bare : h ≤ (q:ℝ)+t) (above : (q:ℝ)+1 < h)
    (stock : r = z+l*P.G.card+(promote P q h X a).card)
    (small : (P.G ∩ owners X).card ≤ z)
    (cap : z+x ≤ P.s 2+(uppers X).card+(promote P q h X a).card)
    (pay : P.s 0+(promote P q h X a).card * ⌈h-((q:ℝ)-a)⌉₊ =
      BidFirst.cost P q t h X a + l*P.Gᶜ.card + x) : Solvable P.v P.s := by
  obtain ⟨A,B,sub,subB,dis,k,n⟩ := Nonpositive.choose M small cap
  obtain ⟨ca,cb,cc⟩ := Nonpositive.stocks M A B
  refine BidFirst.close (l:=l) ?_ ?_ cc (Nonpositive.safe M above bare sub subB dis)
  · omega
  rw [cb,b_count M.choice,M.stock]
  omega

end EFX.Board.Selection
