import JointMass
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Energy cost of changing the selected tuple -/

namespace DecimalFixedPoint.Sieve

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private theorem root_norm (x y : ι → ℝ) :
    (Real.sqrt (∑ i, x i^2) - Real.sqrt (∑ i, y i^2))^2 ≤ ∑ i, (x i-y i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ x y
  have hp : 0 ≤ ∑ i, x i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hp' : 0 ≤ ∑ i, y i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul hp] at h1
  rw [sub_sq,Real.sq_sqrt hp,Real.sq_sqrt hp']
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith only [h1, le_abs_self (∑ i, x i*y i)]

noncomputable def label_root (x : ι → ℝ) (f : ι → κ) (j : κ) : ℝ :=
  Real.sqrt (∑ i, (if f i = j then x i else 0)^2)

/-- Keep the failure label in the sum. Dropping it after this estimate
can only reduce the cost. -/
theorem label_loss (x y : ι → ℝ) (f g : ι → κ) :
    ∑ j, (label_root x f j - label_root y g j)^2 ≤
    (∑ i, (x i - y i)^2) + ∑ i, if f i = g i then 0 else x i^2 + y i^2 := by
  apply le_trans (sum_le_sum fun j _ =>
    root_norm (fun i => if f i = j then x i else 0)
      (fun i => if g i = j then y i else 0))
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : f i = g i
  · have he (j : κ) :
        ((if f i = j then x i else 0) - (if g i = j then y i else 0))^2 =
        if g i = j then (x i - y i)^2 else 0 := by
      by_cases hj : g i = j <;> simp [h,hj]
    simp only [he,if_pos h]
    simp
  · have he (j : κ) :
        ((if f i = j then x i else 0) - (if g i = j then y i else 0))^2 =
        (if f i = j then x i^2 else 0) + (if g i = j then y i^2 else 0) := by
      by_cases h1 : f i = j
      · have h2 : g i ≠ j := fun e => h (h1.trans e.symm)
        simp [h1,h2]
      by_cases h2 : g i = j <;> simp [h1,h2]
    simp only [he,sum_add_distrib,if_neg h]
    simpa using (add_le_add_left (sq_nonneg (x i-y i)) (x i^2+y i^2))

end DecimalFixedPoint.Sieve
