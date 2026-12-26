import Span

/-! # GCD checks for short-period coverings of the two sequences -/

namespace DecimalFixedPoint.Span

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 2000000 in
theorem both :
    safe ((370*10^666+1)/2177) 930 (common 20 0) ∧
    safe ((740*10^733+1)/2391) 199 (common 20 0) := by
  checkBoth 20

#print axioms both

end DecimalFixedPoint.Span
