import Cover
import SpanCheck

/-! # The two-prime sequences cannot be covered using periods up to 1,048,576 -/

namespace DecimalFixedPoint.Span

open Rays

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

theorem first_clean (i : ℕ) : Clean first (common 20 0*i) (common 20 0) := by
  simpa only [zero_add] using escape (t := 0) first_integral both.1 i

theorem second_clean (i : ℕ) : Clean second (3+common 20 0*i) (common 20 0) :=
  escape (t := 3) second_integral both.2 i

theorem uncovered (s : Series) (hs : s = first ∨ s = second) (N : ℕ) :
    ∃ u, N ≤ u ∧
      (∀ k, 1 ≤ k → k ≤ 1048576 → Nat.Coprime (s.term u) (s.term (u+k))) ∧
      ∀ f, f ∣ s.term u → 1 < f → 1048576 < f := by
  rcases hs with rfl | rfl
  · exact arbitrarily_late (j := 20) (t := 0) first_integral (by decide) both.1 N
  · exact arbitrarily_late (j := 20) (t := 3) second_integral (by decide) both.2 N

end DecimalFixedPoint.Span
