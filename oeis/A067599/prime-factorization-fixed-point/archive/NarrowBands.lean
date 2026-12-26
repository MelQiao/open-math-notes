import NarrowParts

/-! # Sixteen places, smallest prime at least 11 -/

namespace DecimalFixedPoint.Narrow

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem band2 : (blocks 2 3).accept = true := by checkBlocks 2 3

theorem band5 : (blocks 5 18).accept = true := by checkBlocks 5 18

end DecimalFixedPoint.Narrow
