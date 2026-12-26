import TinyRare
import PairLong
import Tri262

/-! # Length bounds for every short cofactor, with no condition on its exponents -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Progression

variable {m q d : ℕ}

theorem other (hm : 2 ≤ m) (hq : Nat.Prime q) (hb : m-10 < 10^6)
    (hmax : ∀ p ∈ m.primeFactors, p < q) (ha : a (m*q) = m*q)
    (hd : (Nat.digits 10 q).length = d) :
    m = 2187 ∨ m = 2401 ∨ (345812 ≤ d ∧
      (d ≤ 1000000 → (d,m-10,10*a m) ∈ exceptions.tail) ∧
      (d < 581045 → m = 83349 ∨ m = 250047)) :=
  rare hm hq hb hmax ha hd Tri.test262

set_option exponentiation.threshold 103000 in
theorem digits_bound (hm : 2 ≤ m) (hq : Nat.Prime q) (hb : m-10 < 10^6)
    (hmax : ∀ p ∈ m.primeFactors, p < q) (ha : a (m*q) = m*q) : 10^102225 ≤ m*q := by
  rcases other hm hq hb hmax ha rfl with rfl|rfl|⟨hd,_⟩
  · have hlt := hmax 3 (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩)
    have ht := pair_long (by decide : Nat.Prime 3) hq hlt (by decide : 1 ≤ 7)
      (le_refl 1) (by rw [pow_one];exact ha)
    rw [pow_one] at ht
    exact ht
  · have hlt := hmax 7 (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩)
    have ht := pair_long (by decide : Nat.Prime 7) hq hlt (by decide : 1 ≤ 4)
      (le_refl 1) (by rw [pow_one];exact ha)
    rw [pow_one] at ht
    exact ht
  exact ((Nat.lt_digits_length_iff (b:=10) (by decide) q).mp (by omega : 102225 <
    (Nat.digits 10 q).length)).trans (Nat.le_mul_of_pos_left q (by omega))

end DecimalFixedPoint.Tiny

