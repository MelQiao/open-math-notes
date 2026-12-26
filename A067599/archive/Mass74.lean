import Mass

namespace DecimalFixedPoint.Span

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 34000000 in
theorem mass74 : safe ((740*10^733+1)/2391) 199 (mass (2^20)) := by
  checkMass 20 740 733 2391 199

#print axioms mass74

end DecimalFixedPoint.Span
