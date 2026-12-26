import FourLift
import TriBatch

/-! # No survivor of the square-ending lift with both middle exponents one -/

namespace DecimalFixedPoint.Four

elab "verifyFourLifts" : tactic => Tri.certify 4 squareJobs

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem square_checked : squareJobs.accept = true := by verifyFourLifts
#print axioms square_checked

end DecimalFixedPoint.Four
