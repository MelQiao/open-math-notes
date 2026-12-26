import UniformScan
import TriBatch

/-! # Finite certificate for the length bound -/

namespace DecimalFixedPoint.Uniform

elab "checkFifteen" : tactic => Tri.certify 30000 (all (10^15))

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem checked : (all (10^15)).accept = true := by checkFifteen
#print axioms checked

end DecimalFixedPoint.Uniform
