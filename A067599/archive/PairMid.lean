import PairLarge
import Mid74

/-! # At least 81,579 digits in the two-prime case -/

namespace DecimalFixedPoint

set_option exponentiation.threshold 82000 in
theorem pair_mid {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1 ≤ u) (hv : 1 ≤ v) (he : OeisA67599.a (p^u*q^v) = p^u*q^v) :
    10^81578 ≤ p^u*q^v := by
  refine threshold (B := 81576) (by intros; omega) ?_ hp hq hlt hu hv he
  intro t ht hh
  exact DecimalFermat.mid74 ht (by omega)

#print axioms pair_mid

end DecimalFixedPoint
