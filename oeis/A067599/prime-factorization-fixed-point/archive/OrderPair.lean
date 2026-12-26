import OrderSize
import Mass37
import Mass74

/-! # Two fixed supports for the two-prime progressions -/

namespace DecimalFixedPoint.Span

open Rays

set_option maxRecDepth 65536
set_option exponentiation.threshold 2600

theorem first_narrow :
    ∃ P : ℕ, Support first 0 (2^20) P ∧ P.primeFactors.card ≤ 110 ∧
      (∀ q : ℕ, q.Prime → q ∣ P → 4096 < q) ∧ narrow first 0 (2^20) P := by
  obtain ⟨P,hP,hl,hu⟩ := narrow_of_small (s:=first) (t:=0) (b:=2210)
    first_integral (by decide) mass37 (by decide +kernel) (by decide)
  exact ⟨P,hP,by omega,hu⟩

theorem second_narrow :
    ∃ P : ℕ, Support second 3 (2^20) P ∧ P.primeFactors.card ≤ 121 ∧
      (∀ q : ℕ, q.Prime → q ∣ P → 4096 < q) ∧ narrow second 3 (2^20) P := by
  obtain ⟨P,hP,hl,hu⟩ := narrow_of_small (s:=second) (t:=3) (b:=2434)
    second_integral (by decide) mass74 (by decide +kernel) (by decide)
  exact ⟨P,hP,by omega,hu⟩

end DecimalFixedPoint.Span
