import TriBatch

namespace DecimalFixedPoint.Tri

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem verified : catalogue.valid = true := by
  rw [← rowJobs_valid]
  verifyRows

theorem size : catalogue.rows.length = 713 := by decide +kernel
theorem survivors : catalogue.live.length = 389 := by decide +kernel

#print axioms verified

end DecimalFixedPoint.Tri
