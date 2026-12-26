import SuffixRepeated
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # The final valuation test for four large prefixes -/

namespace DecimalFixedPoint.Fiber

private theorem unit_diff {x y : ℚ} (hx : x ≠ 0) (hx' : padicValRat 2 x = 0)
    (hy : y = 0 ∨ 0 < padicValRat 2 y) : padicValRat 2 (x-y) = 0 := by
  rcases hy with rfl | hy
  · rwa [sub_zero]
  have h₁ : y ≠ 0 := fun e => by simp [e] at hy
  have h₂ : x + -y ≠ 0 := by
    rw [← sub_eq_add_neg]
    exact sub_ne_zero.mpr (fun e => by rw [← e,hx'] at hy;omega)
  rw [sub_eq_add_neg,padicValRat.add_eq_of_lt h₂ hx (neg_ne_zero.mpr h₁),hx']
  rwa [padicValRat.neg,hx']

/-- Here 10^v is the minimum decimal place value of the penultimate
primes and k is the number of digits of the common last prime. -/
theorem digit_residue {p A B w : ℚ} {v k : ℕ}
    (hp : p ≠ 0) (hp' : padicValRat 2 p = 0)
    (ha : A = 0 ∨ 0 < padicValRat 2 A)
    (hb : B ≠ 0) (hb' : padicValRat 2 B = 0) (hw : w ≠ 0)
    (he : p-A = (10^(3*v)*B)/(10^(2*(k+2))*w^3)) : k % 3 = 1 := by
  have h := unit_diff hp hp' ha
  have ht : (10 : ℚ) ≠ 0 := by decide
  have h₁ : padicValRat 2 10 = 1 := by
    change padicValRat 2 ↑(10 : ℕ) = _
    rw [padicValRat.of_nat]
    have hu : 2^1 ∣ 10 := by decide
    have hv : ¬2^2 ∣ 10 := by decide
    rw [padicValNat_dvd_iff_le (by decide : (10 : ℕ) ≠ 0)] at hu hv
    omega
  rw [he,padicValRat.div (mul_ne_zero (pow_ne_zero _ ht) hb)
    (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hw)),
    padicValRat.mul (pow_ne_zero _ ht) hb,
    padicValRat.mul (pow_ne_zero _ ht) (pow_ne_zero _ hw),
    padicValRat.pow,padicValRat.pow,padicValRat.pow,h₁,hb'] at h
  push_cast at h
  omega

#print axioms digit_residue

end DecimalFixedPoint.Fiber
