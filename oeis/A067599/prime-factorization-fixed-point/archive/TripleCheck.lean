import TripleScan
import TriBatch

namespace DecimalFixedPoint.ThreeEnd

elab "testFirst" : tactic => Tri.certify 1800 (branches true)
elab "testMiddle" : tactic => Tri.certify 1800 (branches false)

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem first : (branches true).accept = true := by testFirst

theorem middle : (branches false).accept = true := by testMiddle

#print axioms first
#print axioms middle

end DecimalFixedPoint.ThreeEnd
