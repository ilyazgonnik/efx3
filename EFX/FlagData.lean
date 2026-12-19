import EFX.JumpMenu

noncomputable section
namespace EFX.Board
open Dense
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Board ι}
variable {q r : ℕ} {t h : ℝ} {X : ι → Jump.Pick} {i j : ι}
variable {m a : ℝ} {w l : ι}

theorem Book.flag_data (H : P.Book q t h X r)
    (reg : ∀ b ∈ P.G, P.shift q h b ≠ 0) (ne : ∀ b ∈ P.G, P.R b ≠ t)
    (hard : h-q < t) {N : Finset ι} (active : N = P.G.filter (fun b => h-q < P.R b)) :
    (N ∩ owners X) ⊆ N ∧ uppers X ⊆ N \ (N ∩ owners X) ∧
    (∀ b ∈ N, 0 < P.R b - (h-q)) ∧ 0 < t-(h-q) ∧
    (∀ b ∈ N ∩ owners X, 0 < P.shift q h b ∧
       P.R b-(h-q)-P.shift q h b ≤ t-(h-q)) ∧
    (∀ b ∈ (N \ (N ∩ owners X)) \ uppers X,
       P.shift q h b ≤ 0 ∧ P.R b-(h-q) ≤ t-(h-q)) ∧
    (∀ b ∈ uppers X, t-(h-q) < P.R b-(h-q) ∧
       P.shift q h b ≤ P.R b-(h-q)-(t-(h-q))) := by
  have xy (b : ι) (u : b ∈ uppers X) : b ∈ P.G ∧ t < P.R b ∧
      P.surplus q t h b = ((q : ℝ)+1)*P.R b - (q+t) := by
    have ch := H.choice b
    rw [(mem_uppers _ _).mp u] at ch
    exact ⟨ch.2.2,lt_of_le_of_ne ch.2.1 (ne b ch.2.2).symm,upper_eq ch⟩
  have gg (b : ι) (u : b ∈ N) := Finset.mem_filter.mp (active ▸ u :
    b ∈ P.G.filter (fun b => h-q < P.R b))
  refine ⟨Finset.inter_subset_left,?_,fun b u => sub_pos.mpr (gg b u).2,sub_pos.mpr hard,
    ?_,?_,?_⟩
  · intro b u
    obtain ⟨bg,lt,_⟩ := xy b u
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · rw [active]; exact Finset.mem_filter.mpr ⟨bg,hard.trans lt⟩
    · simp [(mem_uppers _ _).mp u]
  · intro b u
    obtain ⟨un,own⟩ := Finset.mem_inter.mp u
    have ch := H.choice b
    rw [(mem_owners _ _).mp own] at ch
    have eq := title_eq ch
    refine ⟨lt_of_le_of_ne ?_ (reg b (gg b un).1).symm,?_⟩
    · unfold shift; linarith only [eq,P.surplusB q t h b]
    · unfold shift; linarith only [eq,P.surplusU q t h b]
  · intro b u
    obtain ⟨un,nu⟩ := Finset.mem_sdiff.mp u
    obtain ⟨bn,no⟩ := Finset.mem_sdiff.mp un
    have co : X b ≠ none := fun e => no (Finset.mem_inter.mpr ⟨bn,(mem_owners _ _).mpr e⟩)
    have cu : X b ≠ some true := fun e => nu ((mem_uppers _ _).mpr e)
    have e : X b = some false := by
      rcases z : X b with _|(_|_)
      · exact (co z).elim
      · rfl
      · exact (cu z).elim
    have ch := H.choice b
    rw [e] at ch
    refine ⟨?_,sub_le_sub (show P.R b ≤ t from ch.2) le_rfl⟩
    unfold shift; linarith only [lower_eq ch,P.surplusC q t h b]
  · intro b u
    obtain ⟨_,lt,eq⟩ := xy b u
    refine ⟨sub_lt_sub_right lt _,?_⟩
    unfold shift; linarith only [eq,P.surplusC q t h b]

end EFX.Board
