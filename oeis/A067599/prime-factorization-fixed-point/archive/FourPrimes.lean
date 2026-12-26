import FourFinish
import FourLiftCheck
import FourSideCheck
import FourHighCheck
import Powerful
import Uniform

/-! # Four different prime factors force the largest to appear just once -/

namespace DecimalFixedPoint
open OeisA67599

theorem four_last {p r s q u v z w : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (hq : q.Prime)
    (pr : p < r) (rs : r < s) (sq : s < q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (ha : a (p^u*r^v*s^z*q^w) = p^u*r^v*s^z*q^w) : w = 1 := by
  have hn : 2 ≤ p^u*r^v*s^z*q^w :=
    (((hp.two_le.trans (Nat.le_self_pow (by omega) p)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hr.pos _))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hs.pos _))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  exact Four.last_of_once Four.square_checked Four.side_checked Four.high_checked
    hp hr hs hq pr rs sq hu hv hz hw ha (fifteen_digits hn ha) (prime_once hn ha)

#print axioms four_last

end DecimalFixedPoint
