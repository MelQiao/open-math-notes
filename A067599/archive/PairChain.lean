import TinyDigits
import Chain37
import Chain74
import ChainNext
import ChainEnd37
import ChainEnd74

/-! # At least 140,434 digits for two distinct primes and for short cofactors -/

namespace DecimalFixedPoint

set_option exponentiation.threshold 141000

open DecimalFermat

theorem pair_chain {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1 ≤ u) (hv : 1 ≤ v) (he : OeisA67599.a (p^u*q^v) = p^u*q^v) :
    10^140433 ≤ p^u*q^v := by
  refine threshold (B := 140431) ?_ ?_ hp hq hlt hu hv he
  · intro t ht hh
    by_cases a : t < 123
    · exact more37 ht a
    by_cases b : t < 143
    · exact chain37 (by omega) b
    exact chainEnd37 (by omega) (by omega)
  · intro t ht hh
    by_cases a : t < 410
    · exact mid74 ht a
    by_cases b : t < 513
    · exact more74 (by omega) b
    by_cases c : t < 578
    · exact chain74 (by omega) c
    by_cases d : t < 670
    · exact chainNext (by omega) d
    exact chainEnd74 (by omega) (by omega)

theorem Tiny.chain_bound {m q : ℕ} (hm : 2 ≤ m) (hq : Nat.Prime q) (hb : m-10 < 10^6)
    (hmax : ∀ p ∈ m.primeFactors, p < q) (ha : OeisA67599.a (m*q) = m*q) :
    10^140433 ≤ m*q := by
  rcases Tiny.other hm hq hb hmax ha rfl with rfl|rfl|⟨hd,_⟩
  · have hlt := hmax 3 (Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
    have h := pair_chain (by decide : Nat.Prime 3) hq hlt (by decide : 1 ≤ 7)
      (le_refl 1) (by rw [pow_one]; exact ha)
    rw [pow_one] at h
    exact h
  · have hlt := hmax 7 (Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
    have h := pair_chain (by decide : Nat.Prime 7) hq hlt (by decide : 1 ≤ 4)
      (le_refl 1) (by rw [pow_one]; exact ha)
    rw [pow_one] at h
    exact h
  exact ((Nat.lt_digits_length_iff (b := 10) (by decide) q).mp (by omega : 140433 <
    (Nat.digits 10 q).length)).trans (Nat.le_mul_of_pos_left q (by omega))

#print axioms pair_chain
#print axioms Tiny.chain_bound

end DecimalFixedPoint
