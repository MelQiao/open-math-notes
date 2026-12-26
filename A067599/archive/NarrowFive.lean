import NarrowParts

/-! # Sixteen places, smallest prime 5 -/

namespace DecimalFixedPoint.Narrow

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem case5 : (trial bound (tree bound 8) 1 0 bound 5).accept = true := by checkRest 5 1

end DecimalFixedPoint.Narrow
