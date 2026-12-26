import PeriodJump

/-! # Two long primes, one crossing the decimal cut -/

namespace DecimalFixedPoint.Progression

variable {M V F G D u p q c d a b i j h r : ℕ}

/-- The constant D is the positive number u - 10 V. The first block
has one negative term and the second has two. Modulo the smaller power
of ten their product has only positive terms. -/
theorem two_large (hf : 0<F) (hg : 0<G) (hd : 0<D)
    (hm : V*M*p*q+D=u*10^h) (hp : F*p+c=a*10^i) (hq : G*q+d+G*10^r=b*10^j) :
    10^(min h (min i j)) ≤ (D*F*G+V*M*c*d)*(V*M*c*G+1) := by
  have he : D*F*G+V*M*c*d+V*M*c*G*10^r + V*M*a*G*q*10^i =
      V*M*c*b*10^j + F*G*u*10^h := by
    linear_combination F*G*hm + V*M*c*hq - V*M*G*q*hp
  apply two_terms (by positivity) (t:=r)
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right
    (pow_dvd_pow 10 (min_le_of_right_le (min_le_left i j) : min h (min i j) ≤ i))
    (V*M*a*G*q))).mpr
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right
    (pow_dvd_pow 10 (min_le_of_right_le (min_le_right i j))) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow 10 (min_le_left h (min i j))) _)

end DecimalFixedPoint.Progression
