import SmoothBatch

/-! # Certificate for all the smooth factorizations -/

namespace DecimalFixedPoint.Smooth

elab "checkSmoothLeft" : tactic => Smooth.certify 24000 (walk true 1 1 table blank)
elab "checkSmoothRight" : tactic => Smooth.certify 24000 (tails table)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem forward_checked : (walk true 1 1 table blank).accept = true := by checkSmoothLeft
#print axioms forward_checked

theorem backward_checked : (tails table).accept = true := by checkSmoothRight
#print axioms backward_checked

theorem checked : search.accept = true := Tri.Jobs.split forward_checked backward_checked

end DecimalFixedPoint.Smooth
