import OrderBound
import CubicDigits

/-! # Large common factors of two candidates force their widths far apart -/

namespace DecimalFixedPoint.PowerOrder

open OeisA67599 Progression

variable {m d h f t u v q : ℕ}

theorem code_ne (hm : 2 ≤ m) (i : ℕ) : a m ≠ 10^i := by
  intro he
  apply Cubic.no_zero_run (g:=i) hm (by omega)
  exact he ▸ dvd_refl _

theorem common (hm : 2 ≤ m) (hd : fits m d) (hd' : fits m (d+h))
    (h₁ : f ∣ term m d) (h₂ : f ∣ term m (d+h)) (hp : 0 < h)
    (hu : 0 < u) (hv : 0 < v) (hw : a m ^ u ≤ 10^v)
    (hf : 2*10^(2*(v*t)) ≤ (m-10)*f) :
    3*u*v*t^2 ≤ h := by
  have he : (m-10)*f ∣ 10*a m*10^d+1 := (Nat.dvd_div_iff_mul_dvd hd).mp h₁
  have he' : (m-10)*f ∣ 10*a m*10^(d+h)+1 := (Nat.dvd_div_iff_mul_dvd hd').mp h₂
  have hh := (Nat.modEq_zero_iff_dvd.mpr he).mul_right (10^h)
  rw [add_mul,one_mul,zero_mul,mul_assoc,← pow_add] at hh
  have hr := Nat.ModEq.add_left_cancel' _ (hh.trans (Nat.modEq_zero_iff_dvd.mpr he').symm)
  rw [show 10*a m*10^d=a m*10^(d+1) by ring] at he
  exact quadratic he (code_ne hm) hu hv hw hf hp hr

/-- The period of the decimal expansion of 1/q for the last prime q. -/
theorem reciprocal (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (he : a (m*q) = m*q) (hu : 0 < u) (hv : 0 < v) (hw : a m ^ u ≤ 10^v)
    (hf : 2*10^(2*(v*t)) ≤ q) (hp : 0 < h) (hh : 10^h ≡ 1 [MOD q]) :
    3*u*v*t^2 ≤ h := by
  have hd := (last_prime_iff hm hq hmax).mp he
  unfold shift at hd
  rw [show ∀ w : ℕ, 10*a m*10^w=a m*10^(w+1) from fun w => by ring] at hd
  exact quadratic (dvd_of_mul_left_eq _ hd) (code_ne hm) hu hv hw hf hp hh

end DecimalFixedPoint.PowerOrder
