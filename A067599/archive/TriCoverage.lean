import TriBatch

namespace DecimalFixedPoint.Tri

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem exhaustive : (scan catalogue).accept = true := by verifyScan

#print axioms exhaustive

end DecimalFixedPoint.Tri
