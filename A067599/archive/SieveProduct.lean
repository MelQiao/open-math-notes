import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A signed lower weight and an independent upper approximation -/

namespace DecimalFixedPoint.Sieve

variable {I J U V E D L : ℝ}

theorem error_product (hi : 0 ≤ I) (hj : 0 ≤ J) (hu : I ≤ U) (hv : J ≤ V)
    (he : U-I ≤ E) (hd : V-J ≤ D) : I*J ≤ U*V ∧ U*V-I*J ≤ E*V+U*D := by
  have hu' := hi.trans hu
  have hv' := hj.trans hv
  refine ⟨mul_le_mul hu hv hj hu',?_⟩
  calc
    U*V-I*J = (U-I)*V+I*(V-J) := by ring
    _ ≤ E*V+U*D := add_le_add (mul_le_mul_of_nonneg_right he hv')
      (mul_le_mul hu hd (sub_nonneg.mpr hv) hu')

/-- L may be negative. The error term uses the upper bound V. -/
theorem signed_lower (hu : I ≤ U) (he : U-I ≤ E) (hv : 0 ≤ V) (hl : L ≤ V) :
    U*L-E*V ≤ I*L := by
  have hx := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)
  have hy := mul_le_mul_of_nonneg_right he hv
  linarith

theorem model_gain {a b c p q v δ : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hs : b+c ≤ δ*a) (hl : 4*δ*p ≤ q) (he : v ≤ δ*p) :
    2*δ*a*p ≤ a*q-b*p-c*p-a*v := by
  have h1 := mul_le_mul_of_nonneg_right hs hp
  have h2 := mul_le_mul_of_nonneg_left hl ha
  have h3 := mul_le_mul_of_nonneg_left he ha
  linarith

#print axioms error_product
#print axioms signed_lower
#print axioms model_gain

end DecimalFixedPoint.Sieve
