import FermatSteps

/-! # The test262 262,474-digit quotient in the three-prime table -/

namespace DecimalFixedPoint.Tri

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000000 in
theorem test262 : ¬Nat.Prime ((35730*10^262474+1)/83339) := by
  decimalWitness 3573 83339 262475

#print axioms test262

end DecimalFixedPoint.Tri
