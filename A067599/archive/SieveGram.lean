import PeriodCost
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.GeomSum

/-! # A row sum bound for the dual additive large sieve -/

namespace DecimalFixedPoint.Sieve

open Finset ComplexConjugate

variable {ι κ : Type*} (I : Finset ι) (J : Finset κ)

private theorem weighted_rows (x : ι → ℝ) (B : ι → ι → ℝ) {R : ℝ}
    (hs : ∀ i k, B i k = B k i) (hp : ∀ i k, 0 ≤ B i k)
    (h : ∀ i ∈ I, ∑ k ∈ I, B i k ≤ R) :
    ∑ i ∈ I, ∑ k ∈ I, x i * x k * B i k ≤ R * ∑ i ∈ I, (x i)^2 := by
  have he : ∑ i ∈ I, ∑ k ∈ I, (x k)^2 * B i k =
      ∑ i ∈ I, ∑ k ∈ I, (x i)^2 * B i k := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [hs k i]
  have hu : ∑ i ∈ I, ∑ k ∈ I, (x i)^2 * B i k ≤ R * ∑ i ∈ I, (x i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, mul_comm R]
    exact mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)
  have hv : ∑ i ∈ I, ∑ k ∈ I, 2 * (x i * x k * B i k) ≤
      ∑ i ∈ I, ∑ k ∈ I, ((x i)^2 * B i k + (x k)^2 * B i k) := by
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
    linarith only [mul_nonneg (sq_nonneg (x i - x k)) (hp i k)]
  simp only [← mul_sum, sum_add_distrib] at hv
  simp only [← mul_sum] at he hu
  linarith only [he, hu, hv]

/-- Each test frequency needs only an absolute row bound for the Gram matrix.
The coefficients can have arbitrary phase. -/
theorem dual_gram (a : ι → ℂ) (z : ι → κ → ℂ) {R : ℝ}
    (h : ∀ i ∈ I, ∑ k ∈ I, ‖∑ j ∈ J, z i j * conj (z k j)‖ ≤ R) :
    ∑ j ∈ J, ‖∑ i ∈ I, a i * z i j‖ ^ 2 ≤ R * ∑ i ∈ I, ‖a i‖ ^ 2 := by
  let B := fun i k => ∑ j ∈ J, z i j * conj (z k j)
  have hs (i k : ι) : ‖B i k‖ = ‖B k i‖ := by
    rw [← Complex.norm_conj (B i k)]
    simp only [B, map_sum, map_mul, starRingEnd_self_apply]
    exact congrArg norm (sum_congr rfl fun j _ => mul_comm ..)
  have he : ((∑ j ∈ J, ‖∑ i ∈ I, a i * z i j‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ k ∈ I, a i * conj (a k) * B i k := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj',
      map_sum, map_mul, B, sum_mul, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [← Complex.norm_of_nonneg (sum_nonneg fun j hj => sq_nonneg _), he]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (weighted_rows I (fun i => ‖a i‖) (fun i k => ‖B i k‖)
    hs (fun i k => norm_nonneg _) h)
  refine sum_le_sum fun i _ => ?_
  simpa only [norm_mul, Complex.norm_conj] using
    norm_sum_le I (fun k => a i * conj (a k) * B i k)

/-- Cancellation off the diagonal for a finite geometric series. -/
theorem geometric_spacing (z : ℂ) (hz : ‖z‖ = 1) (N : ℕ) :
    ‖∑ j ∈ range N, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_pow, hz, one_pow, norm_one]; norm_num)

#print axioms dual_gram
#print axioms geometric_spacing

end DecimalFixedPoint.Sieve
