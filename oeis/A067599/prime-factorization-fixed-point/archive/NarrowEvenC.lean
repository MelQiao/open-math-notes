import NarrowParts

/-! # Sixteen places, smallest prime 2 with exponent at least 7 -/

namespace DecimalFixedPoint.Narrow

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem case27 : (atPower 2 7).accept = true := by checkPower 2 7

theorem case28 : (atPower 2 8).accept = true := by checkPower 2 8

theorem case29 : (atPower 2 9).accept = true := by checkPower 2 9

theorem case210 : (fromPower 2 10).accept = true := by checkRest 2 10

end DecimalFixedPoint.Narrow
