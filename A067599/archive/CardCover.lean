import FewCover
import Mass37
import Mass74

/-! # No set of at most 1,048,576 fixed factors can cover either family -/

namespace DecimalFixedPoint.Span

open Rays

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

/-- An entire progression of indices avoids all factors on the list. -/
theorem arbitrary_divisors (s : Series) (hs : s = first ∨ s = second)
    (F : Finset ℕ) (hf : F.card ≤ 1048576) :
    ∃ r w, r < w ∧ ∀ i, ∀ f ∈ F, 1 < f → ¬ f ∣ s.term (r+w*i) := by
  rcases hs with rfl | rfl
  · exact escape_progression (K := 2^20) (t := 0) first_integral (by decide) mass37 F hf
  · exact escape_progression (K := 2^20) (t := 3) second_integral (by decide) mass74 F hf

theorem no_cover (s : Series) (hs : s = first ∨ s = second)
    (F : Finset ℕ) (hf : F.card ≤ 1048576) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ f ∈ F, 1 < f → ¬ f ∣ s.term i := by
  obtain ⟨r,w,hr,h⟩ := arbitrary_divisors s hs F hf
  exact ⟨r+w*N,(Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_left _ _),h N⟩

end DecimalFixedPoint.Span
