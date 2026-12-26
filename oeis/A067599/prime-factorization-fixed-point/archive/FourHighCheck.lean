import FourHigh
import TriBatch

/-! # The certified interval checks for w ≥ 3 -/

namespace DecimalFixedPoint.Four

elab "verifyFourHigh" : tactic => Tri.certify 4 highJobs

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem high_checked : highJobs.accept = true := by verifyFourHigh
#print axioms high_checked

end DecimalFixedPoint.Four
