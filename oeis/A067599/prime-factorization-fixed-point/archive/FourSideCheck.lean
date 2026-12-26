import FourSide
import TriBatch

/-! # No survivor of the linear tests on the two middle blocks -/

namespace DecimalFixedPoint.Four

elab "verifyFourSides" : tactic => Tri.certify 1 sideJobs

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem side_checked : sideJobs.accept = true := by verifyFourSides
#print axioms side_checked

end DecimalFixedPoint.Four
