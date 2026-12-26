import AffineScan
import TriBatch

/-! # Exact kernel check for all allowable prime powers and the seven shapes -/

namespace DecimalFixedPoint.Affine

elab "checkAffine" : tactic => Tri.certify 4 jobs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked : jobs.accept = true := by checkAffine
#print axioms checked

end DecimalFixedPoint.Affine
