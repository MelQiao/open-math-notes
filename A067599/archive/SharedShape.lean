import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Lemmas

/-!
# Excluding the coefficient identities forced by a shared last prime

All coefficients in the parametric identities are rational. The use of
the p-adic subspace theorem to obtain the identities is separate.
-/

namespace DecimalFixedPoint.Shared

variable {M A a b c z x y g t : ℚ}

theorem distinct_rates (hm : 3200 < M) (ha : 1 ≤ a) (hA : 31 ≤ A)
    (hc : 10*a < M*c) (hp : 0 < z) (hz : M*a*z^2 < 10*z+1) (hb : b*z=1)
    (hx : 0 < x) (h₁ : b*y+x*M*z=0) (h₂ : 10*a^2*y+x*M*A*c=0) :
    False := by
  have hm' : 0 < M := by linarith
  have ha' : 0 < a := by linarith
  have hc' : 0 < c := pos_of_mul_pos_right (by linarith only [ha,hc] : 0 < M*c) hm'.le
  have h₃ : y+x*M*z^2=0 := by linear_combination z*h₁ - y*hb
  have h₄ : A*c=10*a^2*z^2 := by
    apply mul_left_cancel₀ (show x*M ≠ 0 by positivity)
    linear_combination h₂ - 10*a^2*h₃
  have hz' : z < 1 := by
    by_contra! h
    have h₅ : 3200 < M*a := hm.trans_le (le_mul_of_one_le_right hm'.le ha)
    nlinarith only [hz,h,show 0 ≤ z*(z-1) from mul_nonneg hp.le (by linarith),
      mul_lt_mul_of_pos_right h₅ (by positivity : 0 < z^2)]
  have he : M*(A*c) < M*(c*(10*z+1)) := by
    rw [h₄]
    linarith only [mul_lt_mul_of_pos_left hz (show 0 < 10*a by positivity),
      mul_lt_mul_of_pos_right hc (show 0 < 10*z+1 by positivity)]
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
    (by rw [mul_comm c]; exact mul_le_mul_of_nonneg_right (by linarith only [hz',hA]) hc'.le)
    hm'.le)) he

theorem equal_rates (hm : 3200 < M) (hA : 31 ≤ A)
    (hc : 100000 ≤ M ∨ 1 ≤ 1000*c)
    (hp : 0 < z) (hz : M*z^2 < 10*z+1) (hb : b*z=1)
    (hg : 0 < g) (ht : 1 ≤ 100*t)
    (h₁ : b*(M*t-10)+g*M*z=M+100)
    (h₂ : g*(M*t-10)=10*M*A*c) : False := by
  have hm' : 0 < M := by linarith
  rcases hc with hm₁|hc₁
  · have h₃ : M*t+g*M*z^2=(M+100)*z+10 := by
      linear_combination z*h₁ - (M*t-10)*hb
    have hz' : 200*z < 1 := by
      by_contra! h
      linarith only [hz,h,mul_le_mul_of_nonneg_right hm₁ (sq_nonneg z),
        mul_le_mul_of_nonneg_left h hp.le]
    linarith only [h₃,hm₁,hz',mul_lt_mul_of_pos_left hz' hm',
      mul_le_mul_of_nonneg_left ht hm'.le,show 0 < g*M*z^2 by positivity]
  have hs : (M+100)^2=(b*(M*t-10)-g*M*z)^2+40*M^2*A*c := by
    rw [← h₁]
    linear_combination 4*M*b*z*h₂ + 40*M^2*A*c*hb
  have hv : 31 ≤ 1000*(A*c) :=
    hA.trans (by linarith only [mul_le_mul_of_nonneg_left hc₁ (by linarith : 0 ≤ A)])
  linarith only [hs,hm,mul_le_mul_of_nonneg_left hv (sq_nonneg M),
    mul_lt_mul_of_pos_right hm hm',sq_nonneg (b*(M*t-10)-g*M*z)]

end DecimalFixedPoint.Shared
