import TinyCaps
import TinyRows

/-! # Check the complete list of short prefixes -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Progression Tri

def singles : Bool :=
  (List.range 1001).all fun p =>
    bif Nat.ble 3 p && !(Nat.beq p 5) && primeTest p then
      (List.range 13).all fun u => !(Nat.ble 2 u) || test (p^u) (10*one p u)
    else true

def doubles : Bool :=
  [3,7].all fun p => (List.range 100).all fun r =>
    bif Nat.ble (p+1) r && Nat.ble 7 r && primeTest r then
      (List.range 12).all fun i => (List.range 7).all fun j =>
        test (p^(i+1)*r^(j+1)) (coeff p (i+1) r (j+1))
    else true

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem single_checked : singles = true := by decide +kernel
theorem double_checked : doubles = true := by decide +kernel

end DecimalFixedPoint.Tiny

