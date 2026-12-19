import EFX.BridgeBalance
import EFX.BridgePay

noncomputable section
namespace EFX.Board.Bridge
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Board ι} {X : ι → Jump.Pick} {q r z : ℕ} {i j d : ι} {h t v : ℝ}
variable {N M W : Finset ι} {x y : ι → ℕ}

namespace Gate
variable {w : ι} {a b : ℕ} (U : Gate P q t h X i j d r z v w a b)
include U

theorem move (many : 2 ≤ z)
    (cross : (a+b)*(F P X).card ≤ P.s 0 + b) :
    Solvable P.v P.s := by
  obtain ⟨M,W,S⟩ := U.seats
  let R := (F P X).erase j
  have card : R.card = (F P X).card-1 := Finset.card_erase_of_mem U.pivot
  have eq : (a+b)*(F P X).card = (a+b)*R.card + (a+b) := by
    rw [card,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel U.toLow.num]
  have room := U.room
  rw [← card] at room
  have le : a+b < q := Nat.lt_of_mul_lt_mul_right
    (show (a+b)*R.card < q*R.card by omega)
  have n : R.Nonempty := Finset.card_pos.mp (by
    by_contra! c
    have c0 : R.card = 0 := by omega
    rw [c0,Nat.mul_zero] at eq room
    omega)
  obtain ⟨u,sum,range,bal⟩ := balance n
    (show (a+b)*R.card ≤ P.s 0-a by omega) (show P.s 0-a ≤ q*R.card by omega)
  let x := fun k => if k = w then a else if k ∈ R then u k else 0
  let y := fun k => if k = w then z else if k ∈ R then 0 else q+1
  have un : w ∉ R ∪ M := S.single
  have nw (k : ι) (m : k ∈ R) : k ≠ w := by
    rintro rfl; exact un (Finset.mem_union_left _ m)
  have mw (k : ι) (m : k ∈ M) : k ≠ w := by
    rintro rfl; exact un (Finset.mem_union_right _ m)
  have dis : Disjoint R M := S.disjoint
  have mm (k : ι) (m : k ∈ M) : k ∉ R := fun c => Finset.disjoint_left.mp dis c m
  have rwx (k : ι) (m : k ∈ R) : x k = u k := by simp [x,m,nw _ m]
  have rwy (k : ι) (m : k ∈ R) : y k = 0 := by simp [y,m,nw _ m]
  have mwx (k : ι) (m : k ∈ M) : x k = 0 := by simp [x,mw _ m,mm _ m]
  have mwy (k : ι) (m : k ∈ M) : y k = q+1 := by simp [y,mw _ m,mm _ m]
  have wx : x w = a := by simp [x]
  have wy : y w = z := by simp [y]
  have wl : Wᶜ = insert w (R ∪ M) := S.roster
  have val (l : ι) (o : l ∈ Wᶜ) : wallet P W x y l = rate (P.rho l) (x l) (y l) :=
    if_neg (Finset.mem_compl.mp o)
  have self : wallet P W x y w = rate (P.rho w) a z := by
    rw [val _ (by rw [wl]; exact Finset.mem_insert_self _ _),wx,wy]
  have own (l : ι) (no : l ≠ w) :
      (l ∈ F P X ∧ (a : ℝ)+b ≤ wallet P W x y l ∧
        ∀ k ∈ R, (u k : ℝ)-1 ≤ wallet P W x y l) ∨
      (l ∉ F P X ∧ (q : ℝ)+P.surplus q t h l ≤ wallet P W x y l) := by
    by_cases m : l ∈ W
    · rw [wallet,if_pos m]
      rcases S.covers _ m with g|g
      · exact Or.inr g
      subst l
      rw [U.tie]
      refine Or.inl ⟨U.pivot,le_trans ?_ U.toEvent.book.base_le,?_⟩
      · exact_mod_cast le.le
      intro k km
      have lim : (u k : ℝ) ≤ q := by exact_mod_cast (range k km).2
      linarith only [lim,U.toEvent.book.base_le]
    have c := Finset.mem_compl.mpr m
    rw [val _ c]
    rw [wl,Finset.mem_insert,Finset.mem_union] at c
    rcases c.resolve_left no with f|g
    · rw [rwx l f,rwy l f,rate,Nat.cast_zero,zero_mul,add_zero]
      refine Or.inl ⟨(Finset.mem_erase.mp f).2,?_,fun k km => ?_⟩
      · exact_mod_cast (range _ f).1
      rw [sub_le_iff_le_add]
      exact_mod_cast bal _ f k km
    obtain ⟨gl,pay⟩ := S.upper l g
    rw [mwx l g,mwy l g,rate,Nat.cast_zero,zero_add,Nat.cast_add,Nat.cast_one]
    exact Or.inr ⟨fun f => Finset.mem_compl.mp (Finset.mem_sdiff.mp f).1 gl,pay⟩
  refine solve (x := x) (y := y) S.quota ?_ ?_ ?_
  · rw [wl,Finset.sum_insert un,Finset.sum_union dis,Finset.sum_congr rfl rwx,
      Finset.sum_eq_zero mwx,wx,sum]; omega
  · rw [wl,Finset.sum_insert un,Finset.sum_union dis,Finset.sum_eq_zero rwy,
      Finset.sum_congr rfl mwy,wy,zero_add,Finset.sum_const,smul_eq_mul,Nat.mul_comm,
      S.count,U.stockB,Nat.add_comm]
  intro l k m
  have c := Finset.mem_compl.mpr m
  rw [wl,Finset.mem_insert,Finset.mem_union] at c
  rcases c with eqkw|f|g
  · subst k
    rw [wx,wy]
    by_cases e : l = w
    · subst l
      rw [self]
      exact ⟨fun _ => sub_le_self _ zero_le_one,fun _ => sub_le_self _ (P.rho_pos _).le⟩
    rcases own l e with ⟨fl,pay,_⟩|⟨gl,pay⟩
    · exact mono pay (U.pay_F many fl).2
    exact mono pay (U.nonordinary gl).2
  · rw [rwx _ f,rwy _ f]
    apply pureA
    have lim : (u k : ℝ) ≤ q := by exact_mod_cast (range _ f).2
    by_cases e : l = w
    · rw [e,self]; linarith only [lim,U.buyer.2]
    rcases own l e with ⟨_,_,g⟩|⟨_,pay⟩
    · exact g k f
    linarith only [lim,pay,P.surplus_nn q t h l]
  rw [mwx _ g,mwy _ g]
  apply pureB
  by_cases e : l = w
  · rw [e,self]; exact U.buyer.1
  rcases own l e with ⟨fl,pay,_⟩|⟨gl,pay⟩
  · exact (U.pay_F many fl).1.trans pay
  exact (U.nonordinary gl).1.trans pay

end Gate

end EFX.Board.Bridge
