import Mass

namespace DecimalFixedPoint.Span

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 34000000 in
theorem mass37 : safe ((370*10^666+1)/2177) 930 (mass (2^20)) := by
  checkMass 20 370 666 2177 930

#print axioms mass37

end DecimalFixedPoint.Span
