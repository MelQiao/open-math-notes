import SuffixCenter
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination

/-! # A square prime factor forces the partial derivative to vanish -/

namespace DecimalFixedPoint.Fiber

open Polynomial Finset

private theorem taylor_step {p t w : ℤ} {f : ℤ[X]} (hp : p ≠ 0) (hw : IsCoprime p w)
    (hf : f.eval t = 0) (hd : p^2 ∣ f.eval (p*w+t)) : p ∣ (derivative f).eval t := by
  let n := ((taylor t) f).natDegree
  have hn : ((taylor t) f).natDegree < n + 1 + 1 := by unfold n;omega
  rw [← taylor_eval t f,eval_eq_sum_range' hn,sum_range_succ',sum_range_succ',
    taylor_coeff_zero,hf,zero_mul,add_zero,zero_add,taylor_coeff_one,pow_one] at hd
  have hr : p^2 ∣ ∑ i ∈ range n, ((taylor t) f).coeff (i+1+1)*(p*w)^(i+1+1) := by
    apply dvd_sum
    intro i _
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow p (show 2 ≤ i+1+1 by omega)) _) _
  have he := dvd_sub hd hr
  rw [add_sub_cancel_left,sq,mul_left_comm, mul_dvd_mul_iff_left hp] at he
  exact hw.dvd_of_dvd_mul_right he

/-- The right-hand side of hrow represents the homogeneous form at
the index i, written as a univariate polynomial in the second coordinate. -/
theorem partial_zero {ι : Type*} {I : Finset ι} {w : ι → ℤ} {a b c : ι → ℕ} {k : ℕ}
    {p p₀ x L V μ i t : ℤ} {f : ℤ[X]}
    (hp : p ≠ 0) (hc : IsCoprime p (L*V))
    (he : p=p₀+μ*i+V*t) (hx : p^2 ∣ x+L*i)
    (hk : ∀ l ∈ I, a l + b l + c l = k)
    (hZ : form I w a b c (-V*x) (μ*x-L*p₀) (L*V) = 0)
    (hrow : ∀ z, f.eval z = form I w a b c i z 1)
    (hf : f.eval t = 0) (hs : ((derivative f).eval t).natAbs < p.natAbs) :
    (derivative f).eval t = 0 := by
  obtain ⟨u,v,hu⟩ := hc.of_isCoprime_of_dvd_right (dvd_mul_left V L)
  have hw : IsCoprime p (-v) := ⟨u,-V,by linear_combination hu⟩
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (taylor_step hp hw hf ?_) hs
  rw [hrow]
  apply from_center I w a b c hk hc.pow_left _ _ hZ
  · rw [Int.modEq_iff_dvd,show L*V*i - -V*x = V*(x+L*i) by ring]
    exact dvd_mul_of_dvd_right hx _
  · rw [Int.modEq_iff_dvd,show L*V*(p*(-v)+t)-(μ*x-L*p₀) =
      L*u*p^2-μ*(x+L*i) by linear_combination -L*he - L*p*hu]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right hx _)

#print axioms partial_zero

end DecimalFixedPoint.Fiber
