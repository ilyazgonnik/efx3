import EFX.Tariff
import EFX.ChooseLast

noncomputable section
namespace EFX.Board
open Quota Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Board ι)

/-- The two side totals, measured in units of the preferred type. -/
def fStock (Z : Finset ι) := P.s 0 + P.d * (Z ∩ P.Gᶜ).card
def gStock (Z : Finset ι) := P.s 1 + P.d * (Z ∩ P.G).card

structure Plan (Z : Finset ι) (u ν : ℕ) (U T : Finset ι) (π : ι → ℝ) : Prop where
  price : P.Tariff ν U T π
  depth : P.d + ν ≤ u
  titles : T.card = (Z ∩ P.G).card
  A : (u+1-ν)*P.Gᶜ.card ≤ P.fStock Z
  B : u*P.G.card + U.card = P.s 1 + (P.d+ν)*T.card
  count : Z.card = P.s 2
  winner : ∀ i ∈ Z, i ∉ P.G → (P.d : ℝ) ≤ P.K i
  other : ∀ i ∉ Z, i ∉ P.G → P.K i ≤ (P.d : ℝ)+1

def planned (Z : Finset ι) := ∃ u ν U T π, P.Plan Z u ν U T π

/-- A strip of width one suffices. The two sides need not be ordered
by a single common threshold. -/
structure Strip (Z : Finset ι) : Prop where
  quota : Z.card = P.s 2
  wins : ∀ i ∈ Z, (P.d : ℝ) * P.R i ≤ P.K i
  loses : ∀ i ∉ Z, P.K i ≤ ((P.d : ℝ)+1) * P.R i

variable {P} {Z S : Finset ι} {e u q : ℕ}

omit [DecidableEq ι] in
theorem Strip.f_win (H : P.Strip Z) {i : ι} (iz : i ∈ Z) (ng : i ∉ P.G) :
    (P.d : ℝ) ≤ P.K i := by
  have a := H.wins i iz
  rw [P.outside ng,mul_one] at a
  exact a

omit [DecidableEq ι] in
theorem Strip.f_lose (H : P.Strip Z) {i : ι} (iz : i ∉ Z) (ng : i ∉ P.G) :
    P.K i ≤ (P.d : ℝ)+1 := by
  have a := H.loses i iz
  rw [P.outside ng,mul_one] at a
  exact a

omit [DecidableEq ι] in
theorem Strip.weak (H : P.Strip Z) {i : ι} (iz : i ∉ Z) :
    P.gap i ≤ P.R i := by
  unfold gap
  linarith only [H.loses i iz]

theorem normal_plan (H : P.Strip Z)
    (h : Trial P.G P.R P.gap e (Z ∩ P.G).card)
    (depth : P.d ≤ u) (a : (u+1)*P.Gᶜ.card ≤ P.fStock Z)
    (b : u*P.G.card + e = P.gStock Z) : P.planned Z := by
  obtain ⟨p,y,U,T,cu,ct,price,one,sign⟩ := h
  refine ⟨u,0,U,T,_,normal price one sign,depth,ct,a,?_,H.quota,
    fun _ z g => H.f_win z g,fun _ z g => H.f_lose z g⟩
  rw [cu,ct]
  exact b

theorem complement_plan (H : P.Strip Z)
    (h : Trial P.G P.R (fun i => P.R i - P.gap i) e (P.G \ (Z ∩ P.G)).card)
    (depth : P.d+1 ≤ u) (a : u*P.Gᶜ.card ≤ P.fStock Z)
    (b : u*P.G.card + e = P.gStock Z + (Z ∩ P.G).card) : P.planned Z := by
  obtain ⟨p,y,U,T,cu,ct,price,one,sign⟩ := h
  have sub : Z ∩ P.G ⊆ P.G := fun _ m => (Finset.mem_inter.mp m).2
  have card : (P.G \ T).card = (Z ∩ P.G).card := by
    rw [Finset.card_sdiff_of_subset price.accept.sub,ct,Finset.card_sdiff_of_subset sub]
    have h' := Finset.card_le_card sub
    omega
  refine ⟨u,1,U,P.G \ T,_,complement price one sign,depth,card,by simpa using a,?_,
    H.quota,fun _ z g => H.f_win z g,fun _ z g => H.f_lose z g⟩
  rw [cu,card,Nat.succ_mul,← Nat.add_assoc]
  exact b

theorem choose_depth [Nonempty ι] (H : P.Strip Z) (depth : P.d ≤ q)
    (a : (q+1)*P.Gᶜ.card ≤ P.fStock Z) (b : q*P.G.card + e = P.gStock Z)
    (bound : e < P.G.card)
    (extra : P.d < q ∨ (P.G \ Z).card ≤ e) : P.planned Z := by
  let S := Z ∩ P.G
  have sub : S ⊆ P.G := fun _ hi => (Finset.mem_inter.mp hi).2
  have strong (i : ι) (hi : i ∈ S) : 0 ≤ P.gap i :=
    sub_nonneg.mpr (H.wins i (Finset.mem_inter.mp hi).1)
  have weak (i : ι) (gi : i ∈ P.G) (hi : i ∉ S) : P.gap i ≤ P.R i :=
    H.weak (fun e => hi (Finset.mem_inter.mpr ⟨e,gi⟩))
  have one : ∀ i ∈ P.G, 1 ≤ P.R i := fun i _ => P.one_R i
  have count : (P.G \ Z).card + S.card = P.G.card := by
    unfold S
    rw [Finset.inter_comm Z]
    exact Finset.card_sdiff_add_card_inter P.G Z
  by_cases low : e + S.card < P.G.card
  · rcases neighboring P.R P.gap one sub strong weak low with n|c
    · exact normal_plan H n depth a b
    · have d := extra.resolve_right (by omega)
      exact complement_plan (u := q) H c d
        (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) a) (by rw [← Nat.add_assoc,b])
  let r := e + S.card - P.G.card
  let L := P.G \ S
  have s := Finset.card_le_card sub
  have lc : L.card = P.G.card - S.card := Finset.card_sdiff_of_subset sub
  have lsub : L ⊆ P.G := Finset.sdiff_subset
  let D := fun i => P.R i - P.gap i
  have ls (i : ι) (hi : i ∈ L) : 0 ≤ D i :=
    sub_nonneg.mpr (weak i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
  have lw (i : ι) (gi : i ∈ P.G) (hi : i ∉ L) : D i ≤ P.R i := by
    have si : i ∈ S := Classical.byContradiction fun ni => hi (Finset.mem_sdiff.mpr ⟨gi,ni⟩)
    exact sub_le_self _ (strong i si)
  have eq : r + L.card = e := by unfold r; omega
  rcases neighboring P.R D one lsub ls lw (eq.trans_lt bound) with c|n
  · apply complement_plan (u := q+1) H c (by omega) a
    rw [Nat.succ_mul,← b]
    have cS : S.card = (Z ∩ P.G).card := rfl
    unfold r
    omega
  · have f : (fun i => P.R i - D i) = P.gap := by funext i; unfold D; ring
    have ct : (P.G \ L).card = S.card := by rw [Finset.card_sdiff_of_subset lsub]; omega
    rw [f,eq,ct] at n
    exact normal_plan H n depth a b

end EFX.Board
