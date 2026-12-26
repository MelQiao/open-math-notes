import EvenBatch

namespace DecimalFixedPoint.Even

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checked : allCases.valid = true := by checkEvenCases

#print axioms checked

end DecimalFixedPoint.Even
