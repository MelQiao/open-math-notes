import SmoothCheck
import SmoothLink

/-! # Every decimal fixed point has a prime factor at least 53 -/

namespace DecimalFixedPoint

theorem smooth_bound {n : ℕ} (hn : 2 ≤ n) (ha : OeisA67599.a n = n) :
    ∃ p ∈ n.primeFactors, 53 ≤ p :=
  Smooth.large_factor hn ha Smooth.checked

#print axioms smooth_bound

end DecimalFixedPoint
