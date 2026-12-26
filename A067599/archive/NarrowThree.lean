import NarrowParts

/-! # Sixteen places, smallest prime 3 -/

namespace DecimalFixedPoint.Narrow

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem case31 : (atPower 3 1).accept = true := by checkPower 3 1

theorem case32 : (atPower 3 2).accept = true := by checkPower 3 2

theorem case33 : (atPower 3 3).accept = true := by checkPower 3 3

theorem case34 : (fromPower 3 4).accept = true := by checkRest 3 4

end DecimalFixedPoint.Narrow
