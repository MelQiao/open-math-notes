import IndexPacking
import CardCover

/-! # A million previously chosen terms in either series -/

namespace DecimalFixedPoint.Span

open Rays

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

/-- Each one of the old indices may represent many different prime factors. -/
theorem old_indices (s : Series) (hs : s = first ∨ s = second)
    (S : Finset ℕ) (hS : S.card ≤ 1048576) :
    ∃ r w, r < w ∧ ∀ i, ∀ z ∈ S, (s.term (r+w*i)).Coprime (s.term z) := by
  rcases hs with rfl|rfl
  · exact avoid_terms (K:=2^20) (t:=0) first_integral (by decide) mass37 hS
  · exact avoid_terms (K:=2^20) (t:=3) second_integral (by decide) mass74 hS

theorem coprime_set (s : Series) (hs : s = first ∨ s = second) (N : ℕ) :
    ∃ S : Finset ℕ, S.card = 1048577 ∧ (∀ i ∈ S, N ≤ i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (s.term i).Coprime (s.term j) :=
  pack_terms s 1048576 (old_indices s hs) N 1048577 (by decide)

end DecimalFixedPoint.Span
