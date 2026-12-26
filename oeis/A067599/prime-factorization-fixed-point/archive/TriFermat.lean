import FermatSteps

/-! # The exceptional 158,993-digit quotient in the three-prime table -/

namespace DecimalFixedPoint.Tri

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000000 in
theorem exceptional : ¬Nat.Prime ((3424120*10^158993+1)/4704551) := by
  decimalWitness 342412 4704551 158994

#print axioms exceptional

end DecimalFixedPoint.Tri
