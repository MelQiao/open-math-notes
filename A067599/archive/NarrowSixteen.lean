import NarrowBound
import NarrowEvenA
import NarrowEvenB
import NarrowEvenC
import NarrowThree
import NarrowFive
import NarrowSeven
import NarrowBands

/-! # No fixed point below ten to the sixteenth power -/

namespace DecimalFixedPoint.Narrow

theorem check16 : (all bound).accept = true :=
  assemble case21 case22 case23 case24 case25 case26 case27 case28 case29 case210
    case31 case32 case33 case34 case5 seven band2 band5

theorem sixteen_digits {n : ℕ} (hn : 2 ≤ n) (ha : OeisA67599.a n = n) : 10^16 ≤ n :=
  interval_bound (by decide) check16 hn ha

end DecimalFixedPoint.Narrow
