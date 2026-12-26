import FermatSteps

/-! # The test239 239,790-digit quotient in the three-prime table -/

namespace DecimalFixedPoint.Tri

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000000 in
theorem test239 : ¬Nat.Prime ((366720*10^239790+1)/3272471) := by
  decimalWitness 36672 3272471 239791

#print axioms test239

end DecimalFixedPoint.Tri
