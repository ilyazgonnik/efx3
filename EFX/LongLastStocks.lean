import EFX.LongLastSeed

/-! Inventory and the occupied B-or-C count at the start of circulation. -/
noncomputable section
namespace EFX.Board.Selection.Last
open BidFirst BidFirst.Shifted Dense Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r n l w m y z s p k b c : ℕ} {t h a : ℝ} {X : ι → Jump.Pick} {i j u v d : ι}
variable {D : Layout ι} {T U V Z : Finset ι} {Y W : Allocation ι}

variable {L : Frame P q t h X i j r a l w b m}
namespace Launch
variable (H : Launch L d z s U)
include H


omit H in
theorem subflag {A B : Finset ι} (inc : A ⊆ B) :
    ∑ u ∈ B, flag A u = A.card := by
  rw [← sum_flag]
  exact Finset.sum_subset (Finset.subset_univ B) (fun u _ h => if_neg (fun p => h (inc p)))

theorem stats (R : Roster P q t h X a d Z)
    (sub : V ⊆ (P.Gᶜ \ Z).erase d) (size : V.card = s) :
    (∑ u ∈ P.Gᶜ, H.seed Z V u 0) + (b+1) + s = (P.Gᶜ \ owners X).card*⌈h⌉₊ ∧
    (∑ u ∈ P.Gᶜ, H.seed Z V u 1) = z + s ∧
    (∑ u ∈ P.Gᶜ, H.seed Z V u 2) = (P.Gᶜ ∩ owners X).card ∧
    (∑ u ∈ P.Gᶜ, weight P (H.seed Z V u)) = H.D.count := by
  have e (u : ι) (f : u ∈ P.Gᶜ) :
      H.seed Z V u 0 + flag {d} u * (b+1) + flag V u = flag (P.Gᶜ \ Z) u * ⌈h⌉₊ ∧
      H.seed Z V u 1 = flag {d} u * z + flag V u ∧
      H.seed Z V u 2 = flag (P.Gᶜ ∩ Z) u ∧
      weight P (H.seed Z V u) = P.Gᶜ.card+1 + flag V u + flag {d} u + flag (P.Gᶜ ∩ Z) u := by
    have g := Finset.mem_compl.mp f
    have out : d ∉ V := fun m => (Finset.mem_erase.mp (sub m)).1 rfl
    by_cases c : u ∈ Z
    · have ne : u ≠ d := fun e => R.openD (e ▸ c)
      have uv : u ∉ V := fun m => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (sub m)).2).2 c
      simp [seed,g,c,ne,uv,flag,cb,BidFirst.labels.fst,BidFirst.labels.snd,
        BidFirst.labels.thd,weight]
    by_cases k : u = d
    · subst u
      have pos := H.sel.positive
      simp [seed,g,c,flag,out,ab,BidFirst.labels.fst,BidFirst.labels.snd,
        BidFirst.labels.thd,weight,pos,L.full]
      have := L.room
      omega
    by_cases hV : u ∈ V <;>
      simp [seed,g,c,k,flag,hV,ab,BidFirst.labels.fst,BidFirst.labels.snd,
        BidFirst.labels.thd,weight,L.full]
  have ds : ({d} : Finset ι) ⊆ P.Gᶜ := Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr R.outside)
  have vs : V ⊆ P.Gᶜ := sub.trans ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
  have ts : (P.Gᶜ ∩ Z).card = (P.Gᶜ ∩ owners X).card := by
    have b := Finset.card_sdiff_add_card_inter P.Gᶜ Z
    rw [R.count] at b
    exact Nat.add_left_cancel (b.trans (Finset.card_sdiff_add_card_inter P.Gᶜ (owners X)).symm)
  have ac := Finset.sum_congr (rfl : P.Gᶜ = P.Gᶜ) (fun u f => (e u f).1)
  have bc := Finset.sum_congr (rfl : P.Gᶜ = P.Gᶜ) (fun u f => (e u f).2.1)
  have cc := Finset.sum_congr (rfl : P.Gᶜ = P.Gᶜ) (fun u f => (e u f).2.2.1)
  have wc := Finset.sum_congr (rfl : P.Gᶜ = P.Gᶜ) (fun u f => (e u f).2.2.2)
  have ss : P.Gᶜ \ Z ⊆ P.Gᶜ := Finset.sdiff_subset
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,subflag ds,subflag vs,
    subflag ss,subflag (show P.Gᶜ ∩ Z ⊆ P.Gᶜ from Finset.inter_subset_left),
    Finset.card_singleton,one_mul,size,R.count,ts,Finset.sum_const,nsmul_eq_mul] at ac bc cc wc
  refine ⟨ac,bc,cc,?_⟩
  change _ = P.Gᶜ.card * (P.Gᶜ.card+1) + s + 1 + (P.Gᶜ ∩ owners X).card
  rw [Nat.mul_add,mul_one]
  simpa using wc

theorem launch : ∃ Y, State P H.D H.D.initial 0 Y ∧
    supply Y 0 + H.D.layers*P.Gᶜ.card = P.s 0 ∧
    supply Y 1 + H.D.fuel + H.D.layers*P.G.card = P.s 1 ∧ supply Y 2 = P.s 2 := by
  obtain ⟨Z,R⟩ := roster_exists L.toEvent a H.sel.donor
  have fit : s ≤ ((P.Gᶜ \ Z).erase d).card := by
    rw [Finset.card_erase_of_mem R.pos,R.count]
    have := H.save
    have := L.S.room
    omega
  obtain ⟨V,_,sub,size⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (by simp) fit
  obtain ⟨ac,bc,cc,wc⟩ := H.stats R sub size
  have total (g : Good) :
      supply (H.seed Z V) g = (∑ u ∈ P.G, H.D.base 0 u g) + ∑ u ∈ P.Gᶜ, H.seed Z V u g := by
    simp only [supply,← Finset.sum_add_sum_compl P.G]
    congr 1
    apply Finset.sum_congr rfl
    intro u p; simp [seed,p]
  have ok : State P H.D H.D.initial 0 (H.seed Z V) := by
    refine ⟨⟨le_rfl,by simp,Nat.zero_le _⟩,fun u v => Or.inl (H.seed_safe R V u v),?_,?_,
      fun _ f => H.own R V f,wc.ge⟩
    · intro u g; simp [seed,g]; rfl
    intro u f
    rcases H.admissible f Z V with k|k
    · exact Or.inl k
    exact Or.inr ⟨0,0,le_rfl,k⟩
  refine ⟨_,ok,?_,?_,?_⟩
  · rw [total]
    change _ + l*P.Gᶜ.card = P.s 0
    have := H.stock.1
    have := H.save
    have pay := L.S.pay
    unfold cost at pay
    omega
  · rw [total,H.stock.2.1,bc,L.toEvent.book.stock]
    change _ + (w-U.card-z-s) + l*P.G.card = Jump.B P.G q X + r
    have := H.capacity
    have := L.S.stock
    omega
  rw [total,H.stock.2.2,cc]
  have eq : P.Gᶜ ∩ owners X = owners X \ P.G := by ext; simp [and_comm]
  rw [eq,← L.toEvent.copies,c_count,Finset.inter_comm P.G,add_comm,Finset.card_sdiff_add_card_inter]

end Launch
end EFX.Board.Selection.Last

