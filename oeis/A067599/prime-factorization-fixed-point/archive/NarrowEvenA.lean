import NarrowParts

/-! # Sixteen places, smallest prime 2 with exponent 1 through 3 -/

namespace DecimalFixedPoint.Narrow

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem case21 : (atPower 2 1).accept = true := by checkPower 2 1

theorem case22 : (atPower 2 2).accept = true := by checkPower 2 2

theorem case23 : (atPower 2 3).accept = true := by checkPower 2 3

end DecimalFixedPoint.Narrow
