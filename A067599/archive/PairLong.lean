import PairLarge
import Mid74
import More37
import More74

/-! # At least 102,226 digits for two distinct prime factors -/

namespace DecimalFixedPoint

set_option exponentiation.threshold 103000 in
theorem pair_long {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1 ≤ u) (hv : 1 ≤ v) (he : OeisA67599.a (p^u*q^v) = p^u*q^v) :
    10^102225 ≤ p^u*q^v := by
  refine threshold (B := 102223) ?_ ?_ hp hq hlt hu hv he
  · intro t ht hh
    exact DecimalFermat.more37 ht (by omega)
  · intro t ht hh
    by_cases h : t < 410
    · exact DecimalFermat.mid74 ht h
    exact DecimalFermat.more74 (by omega) (by omega)

#print axioms pair_long

end DecimalFixedPoint

