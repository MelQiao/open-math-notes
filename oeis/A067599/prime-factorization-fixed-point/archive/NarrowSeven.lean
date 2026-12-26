import NarrowScan
import TriBatch

/-! # The finite search with sixteen decimal places, seven -/

namespace DecimalFixedPoint.Narrow

set_option maxRecDepth 65536
set_option maxHeartbeats 0

elab "testSeven" : tactic =>
  Tri.certify 12000 (trial (10^16) (tree (10^16) 8) 1 0 (10^16) 7)

theorem seven : (trial (10^16) (tree (10^16) 8) 1 0 (10^16) 7).accept = true := by testSeven

end DecimalFixedPoint.Narrow
