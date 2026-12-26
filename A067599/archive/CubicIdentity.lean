import CubicLocal
import Mathlib.Data.Real.Basic

/-! # Recovering rational coefficients from the affine quotient over the reals -/

namespace DecimalFixedPoint.Cubic

variable {m x y z a b c u v w q : ℚ}

theorem interpolate (h : ∀ t : ℚ,
    (m*(a+u*t)*(b+v*t)-10)*(c+w*t) =
      1+z*t*((x*t+10*(a+u*t)+1)*y*t+10*(b+v*t)+1)) :
    Match m x y z a b c u v w := by
  have hg (t : ℚ) :
      (m*a*b-10)*c-1+
        (lin m a b c u v w-((10*b+1)*z+10*w))*t+
        (quad m a b c u v w-((10*a+1)*y*z+10*v*z))*t^2+
        (top m u v w-(x+10*u)*y*z)*t^3 = 0 := by
    unfold lin quad top
    linear_combination h t
  constructor
  · linear_combination (hg 1) - (hg (-1))/3 - (hg 2)/6 - (hg 0)/2
  · linear_combination (hg 1)/2 + (hg (-1))/2 - hg 0
  · linear_combination (hg 2)/6 - (hg 1)/2 - (hg (-1))/6 + (hg 0)/2

theorem rational {d e : ℝ} (hq : d+e = (q:ℝ)) (h : ∀ t : ℝ,
    ((m:ℝ)*(a+u*t)*(b+v*t)-10)*(d+e*t) =
      1+z*t*((x*t+10*(a+u*t)+1)*y*t+10*(b+v*t)+1)) :
    ∃ c w : ℚ, c+w = q ∧ Match m x y z a b c u v w := by
  let s := m*a*b-10
  let c := 1/s
  have he : (s:ℝ)*d = 1 := by
    simp only [s]
    push_cast
    simpa only [mul_zero,add_zero,zero_mul] using h 0
  have hs : (s:ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hc : (c:ℝ) = d := by
    rw [show c = 1/s from rfl,Rat.cast_div,Rat.cast_one,div_eq_iff hs,mul_comm,he]
  refine ⟨c,q-c,by ring,interpolate ?_⟩
  intro t
  apply Rat.cast_injective (α := ℝ)
  simp only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,hc]
  rw [← hq,add_sub_cancel_left]
  exact h t

end DecimalFixedPoint.Cubic
