import NarrowParts

/-! # Sixteen places, smallest prime 2 with exponent 4 through 6 -/

namespace DecimalFixedPoint.Narrow

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem case24 : (atPower 2 4).accept = true := by checkPower 2 4

theorem case25 : (atPower 2 5).accept = true := by checkPower 2 5

theorem case26 : (atPower 2 6).accept = true := by checkPower 2 6

end DecimalFixedPoint.Narrow
