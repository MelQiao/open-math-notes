import IndexAvoid

/-! # Constructing pairwise coprime sets of candidate terms -/

namespace DecimalFixedPoint.Span

open Finset Rays

theorem pack_terms (s : Series) (K : ℕ)
    (extendible : ∀ S : Finset ℕ, S.card ≤ K →
      ∃ r w, r < w ∧ ∀ i, ∀ z ∈ S, (s.term (r+w*i)).Coprime (s.term z))
    (N k : ℕ) (hk : k ≤ K+1) :
    ∃ S : Finset ℕ, S.card = k ∧ (∀ i ∈ S, N ≤ i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (s.term i).Coprime (s.term j) := by
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨S,hS,hN,h⟩ := ih (by omega)
    obtain ⟨r,w,hw,hc⟩ := extendible S (by omega)
    let x := N + S.sup id + 1
    let u := r+w*x
    have hu : x ≤ u := (Nat.le_mul_of_pos_left _ (by omega : 0 < w)).trans (Nat.le_add_left _ _)
    have hn : u ∉ S := by
      intro hm
      have he : u ≤ S.sup id := le_sup (f:=id) hm
      unfold x at hu
      omega
    refine ⟨insert u S,by rw [card_insert_of_notMem hn,hS],?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h'
      · exact (Nat.le_add_right _ _).trans ((Nat.le_succ _).trans hu)
      exact hN i h'
    intro i hi j hj hne
    rcases mem_insert.mp hi with h₁|hi <;> rcases mem_insert.mp hj with h₂|hj
    · exact False.elim (hne (h₁.trans h₂.symm))
    · rw [h₁]
      exact hc x j hj
    · rw [h₂]
      exact (hc x i hi).symm
    exact h i hi j hj hne

end DecimalFixedPoint.Span
