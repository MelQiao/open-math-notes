import MarkLayout

/-! # Projecting quiet intervals onto the individual prime blocks -/

namespace DecimalFixedPoint.Marks

open Finset

abbrev Gap := ℕ × ℕ

/-- Half-open intervals of adjacent-pair positions. -/
def interval (g : Gap) := Ico g.1 g.2

def Quiet (n : ℕ) (G : Finset Gap) : Prop :=
  ∀ g ∈ G, ∀ j ∈ interval g, atPos n j = 0

def kept (n : ℕ) (G : Finset Gap) := range (len n - 1) \ G.biUnion interval

def span (u w : ℕ → ℕ) (p : ℕ) := Ico (u p + 1) (u p + w p)

def spans (S : Finset ℕ) (u w : ℕ → ℕ) := S.biUnion (span u w)

def piece (S : Finset ℕ) (u : ℕ → ℕ) (g : Gap) := spans S u len ∩ interval g

def cost (S : Finset ℕ) (u : ℕ → ℕ) (g : Gap) := (piece S u g).card

variable {n : ℕ} {S : Finset ℕ} {u w : ℕ → ℕ} {G : Finset Gap}

theorem Quiet.count_le (hc : Quiet n G) : count n ≤ (kept n G).card := by
  have he : count n = ∑ j ∈ kept n G, atPos n j := by
    symm
    apply sum_subset sdiff_subset
    intro j hj hh
    have h' : j ∈ G.biUnion interval := by
      by_contra hn'
      exact hh (mem_sdiff.mpr ⟨hj,hn'⟩)
    obtain ⟨g,hg,hj'⟩ := mem_biUnion.mp h'
    exact hc g hg j hj'
  have hb := sum_le_card_nsmul (kept n G) (atPos n) 1 (by
    intro j _
    unfold atPos bit
    split <;> omega)
  rwa [← he,smul_eq_mul,mul_one] at hb

theorem Layout.count_spans (h : Layout n S u) (hw : ∀ p ∈ S, w p ≤ len p) :
    ∑ p ∈ S, w p ≤ S.card + (spans S u w).card := by
  have hd : (S : Set ℕ).PairwiseDisjoint (span u w) := by
    intro p hp q hq hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_⟩ := mem_Ico.mp hx
    obtain ⟨_,_⟩ := mem_Ico.mp hy
    have := h.sep p hp q hq hne
    have := hw p hp
    have := hw q hq
    omega
  unfold spans
  rw [card_biUnion hd]
  have he : S.card = ∑ _p ∈ S, 1 := by simp
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [span,Nat.card_Ico]
  omega

/-- An interval avoiding marked positions meets at most one singleton. -/
theorem Layout.piece_le (h : Layout n S u) (hc : Quiet n G) {g : Gap} (hg : g ∈ G)
    {p j : ℕ} (hp : p ∈ S) (hj : j ∈ span u len p) (hi : j ∈ interval g) :
    cost S u g ≤ len p - 1 ∧ cost S u g ≤ g.2 - (u p + 1) := by
  have sub : piece S u g ⊆ span u len p := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨q,hq,hx⟩ := mem_biUnion.mp hx
    by_cases he : p=q
    · rwa [he]
    obtain ⟨_,_⟩ := mem_Ico.mp hi
    obtain ⟨_,_⟩ := mem_Ico.mp hx'
    obtain ⟨_,_⟩ := mem_Ico.mp hj
    obtain ⟨_,_⟩ := mem_Ico.mp hx
    rcases h.sep p hp q hq he with hl|hl
    · have ht := hc g hg (u q) (mem_Ico.mpr (by omega))
      rw [h.start q hq] at ht
      contradiction
    have ht := hc g hg (u p) (mem_Ico.mpr (by omega))
    rw [h.start p hp] at ht
    contradiction
  have sub' : piece S u g ⊆ Ico (u p + 1) g.2 :=
    fun _ hx => mem_Ico.mpr ⟨(mem_Ico.mp (sub hx)).1,(mem_Ico.mp (mem_inter.mp hx).2).2⟩
  have h₁ := card_le_card sub
  have h₂ := card_le_card sub'
  rw [span,Nat.card_Ico] at h₁
  rw [Nat.card_Ico] at h₂
  unfold cost
  omega

theorem Layout.cover (h : Layout n S u) (hw : ∀ p ∈ S, w p ≤ len p)
    {k : ℕ} (hex : ∀ g ∈ G, ∀ j ∈ spans S u w, j ∈ interval g → cost S u g < k) :
    ∑ p ∈ S, w p ≤ S.card + ((kept n G).card +
      ∑ g ∈ G with cost S u g < k, cost S u g) := by
  have sub : spans S u w ⊆ kept n G ∪
      (G.filter fun g => cost S u g < k).biUnion (piece S u) := by
    intro j hj
    obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hj
    have hj' : j ∈ span u len p := Ico_subset_Ico le_rfl (Nat.add_le_add_left (hw p hp) _) hm
    by_cases ht : j ∈ G.biUnion interval
    · obtain ⟨g,hg,hi⟩ := mem_biUnion.mp ht
      exact mem_union_right _ (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hex g hg j hj hi⟩,
        mem_inter.mpr ⟨mem_biUnion.mpr ⟨p,hp,hj'⟩,hi⟩⟩)
    have := h.fits p hp
    have := (mem_Ico.mp hj').2
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega),ht⟩)
  exact (h.count_spans hw).trans (Nat.add_le_add_left ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))) _)

end DecimalFixedPoint.Marks
