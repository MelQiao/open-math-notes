import UniformBound
import UniformCheck

/-! # An unconditional lower bound, with no restriction on the factorization -/

namespace DecimalFixedPoint

theorem fifteen_digits {n : ℕ} (hn : 2 ≤ n) (ha : OeisA67599.a n = n) :
    10^15 ≤ n :=
  Uniform.lower_bound (by decide) Uniform.checked hn ha

#print axioms fifteen_digits

end DecimalFixedPoint
