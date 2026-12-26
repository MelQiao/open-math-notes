import EnergyTest

/-! # Two local inequalities for the fourth moment estimates -/

namespace DecimalFixedPoint.Sieve

/-- After subtracting the constant and linear terms from |z+v|^4,
the remainder is 2*r*t+(2*c+t)^2 with r=|z|^2, t=|v|^2, c=Re(conj(z)*v).
Replacing v by w*v for |w| ≤ 1/10 can only decrease this remainder. -/
theorem fourth_remainder {r t c t' c' : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (ht' : 0 ≤ t') (hc : c^2 ≤ r*t) (hc' : c'^2 ≤ r*t')
    (hw : 100*t' ≤ t) :
    2*r*t'+(2*c'+t')^2 ≤ 2*r*t+(2*c+t)^2 := by
  have h1 : r*t+t^2 ≤ 5*(2*r*t+(2*c+t)^2) := by
    linarith only [mul_nonneg hr ht, hc, sq_nonneg (4*c+t), sq_nonneg (2*c+t)]
  have h2 : 2*r*t'+(2*c'+t')^2 ≤ 10*r*t'+2*t'^2 := by
    linarith only [hc', sq_nonneg (2*c'-t')]
  have h3 := mul_le_mul_of_nonneg_left hw hr
  have h4 := mul_self_le_mul_self (show 0 ≤ 100*t' by positivity) hw
  linarith only [h1,h2,h3,h4,sq_nonneg t',mul_nonneg hr ht']

/-- A quartic correction bounds the weighted test by the indicator
even where the auxiliary function y is large. -/
theorem fourth_indicator {a : ℝ} (ha : 0 ≤ a) (w : ℕ) (x y : ℝ) :
    a*((1-(w:ℝ))*x^2 - 2*(x-y)^2 - a*y^4) ≤ if w = 0 then 1 else 0 := by
  split
  · rename_i hw
    rw [hw,Nat.cast_zero]
    linarith only [mul_nonneg ha (sq_nonneg (x-2*y)), sq_nonneg (1-a*y^2)]
  · rename_i hw
    have h1 : (1:ℝ) ≤ w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw
    have h2 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sq_nonneg x)
    apply mul_nonpos_of_nonneg_of_nonpos ha
    linarith only [h2, sq_nonneg (x-y), mul_nonneg ha (show 0 ≤ y^4 by positivity)]

end DecimalFixedPoint.Sieve
