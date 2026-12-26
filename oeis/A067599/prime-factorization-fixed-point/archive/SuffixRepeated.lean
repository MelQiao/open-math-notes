import BandTriple
import Mathlib.Tactic.LinearCombination

/-! # The exceptional quadratic in a short interval -/

namespace DecimalFixedPoint.Fiber

theorem small_quadratic {m S A B C : ℤ} (hc : IsCoprime S m) (hs : S ≠ 0)
    (h : A*m^2+B*m*S+C*S^2=0)
    (ha : A.natAbs < S.natAbs) (hb : B.natAbs < S.natAbs) : A=0 ∧ B=0 ∧ C=0 := by
  have ha' : S ∣ A*m^2 := by
    refine ⟨-(B*m+C*S),?_⟩
    linear_combination h
  have ha₀ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (hc.pow_right.dvd_of_dvd_mul_right ha') ha
  have hb' : B*m+C*S=0 := by
    apply mul_right_cancel₀ hs
    rw [ha₀] at h
    linear_combination h
  have hb₀ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (hc.dvd_of_dvd_mul_right (show S ∣ B*m from ⟨-C,by linear_combination hb'⟩)) hb
  refine ⟨ha₀,hb₀,mul_right_cancel₀ hs ?_⟩
  rw [hb₀] at hb'
  linear_combination hb'

/-- W and v include the common denominator used in the linear constraint.
The size tests are for the two leading coefficients after elimination. -/
theorem repeated_forced {m S a b c d u v W D R : ℤ}
    (hc : IsCoprime S m) (hs : S ≠ 0) (hv : v ≠ 0) (hw : W ≠ 0) (hd : D ≠ 0)
    (hq : D*(a^2-c*m*a+b*d*m^2)=R*S^2) (hl : W*S=u*m+v*a)
    (ha : (D*(u^2+c*u*v+b*d*v^2)).natAbs < S.natAbs)
    (hb : (-(D*W)*(2*u+c*v)).natAbs < S.natAbs) :
    c^2=4*b*d ∧ 2*v*a=c*v*m+2*W*S := by
  have h : D*(u^2+c*u*v+b*d*v^2)*m^2+(-(D*W)*(2*u+c*v))*m*S+
      (D*W^2-R*v^2)*S^2=0 := by
    linear_combination v^2*hq + D*(W*S-u*m+v*a-c*m*v)*hl
  obtain ⟨h₁,h₂,_⟩ := small_quadratic hc hs h ha hb
  have h₃ := (mul_eq_zero.mp h₁).resolve_left hd
  have h₄ := (mul_eq_zero.mp h₂).resolve_left (neg_ne_zero.mpr (mul_ne_zero hd hw))
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 2 hv)
    linear_combination (2*u+c*v)*h₄ - 4*h₃
  · linear_combination -2*hl - m*h₄

/-- Translate the indices so the first of the three points has
index zero. The numerator of the collinearity test factors. -/
theorem index_det (m a b c d i j : ℤ) :
    (m*b)*(i*(m*b+a*i)*(b+c*j+d*j^2)-j*(m*b+a*j)*(b+c*i+d*i^2)) +
    b*((m*b+a*i)*j*(m*b+a*j)-i*(m*b+a*i)*(m*b+a*j)) =
    i*j*(j-i)*b*(a^2-c*m*a+b*d*m^2) := by ring

theorem interpolation_det (i j r w z : ℚ) :
    (w-r*(1+r*i)*z)*((1+r*j)*z+w*j) -
    (w-r*(1+r*j)*z)*((1+r*i)*z+w*i) = (j-i)*w^2 := by ring

#print axioms small_quadratic
#print axioms repeated_forced
#print axioms index_det
#print axioms interpolation_det

end DecimalFixedPoint.Fiber
