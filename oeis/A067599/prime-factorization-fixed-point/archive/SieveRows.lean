import PeriodCost

/-! # Counting parameters with a large correlation using pairwise row estimates -/

namespace DecimalFixedPoint.Sieve

open Finset

variable {ι κ : Type*} (I : Finset ι) (J : Finset κ)
  (x : ι → κ → ℝ) (y : κ → ℝ) {R E Y c : ℝ}

private theorem rows_square (he : 0 ≤ E)
    (hd : ∀ i ∈ I, ∑ j ∈ J, (x i j)^2 ≤ R)
    (ho : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ∑ j ∈ J, x i j * x k j ≤ E) :
    ∑ j ∈ J, (∑ i ∈ I, x i j)^2 ≤ (I.card:ℝ)*(R+I.card*E) := by
  classical
  have h1 : ∑ j ∈ J, (∑ i ∈ I, x i j)^2 =
      ∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ J, x i j*x k j := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..
  rw [h1]
  have h2 (i : ι) (hi : i ∈ I) : (∑ k ∈ I, ∑ j ∈ J, x i j*x k j) ≤
      R+(I.card:ℝ)*E := by
    calc
      _ ≤ ∑ k ∈ I, ((if k = i then R else 0)+E) := by
        apply sum_le_sum
        intro k hk
        split
        next h =>
          subst k
          simpa only [sq] using (hd i hi).trans (le_add_of_nonneg_right he)
        next h => simpa using ho i hi k hk (Ne.symm h)
      _ = _ := by simp [sum_add_distrib,hi]
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum h2)

/-- A common test vector may correlate strongly with only a small subfamily.
No independence of the rows, and no positivity of their entries, is assumed. -/
theorem row_exceptions (hc : 0 < c) (he : 0 ≤ E)
    (hr : 0 ≤ R) (hy : ∑ j ∈ J, (y j)^2 ≤ Y)
    (hd : ∀ i ∈ I, ∑ j ∈ J, (x i j)^2 ≤ R)
    (ho : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ∑ j ∈ J, x i j * x k j ≤ E)
    (hb : ∀ i ∈ I, c ≤ ∑ j ∈ J, y j * x i j) :
    (I.card:ℝ)*(c^2-Y*E) ≤ Y*R := by
  have hY : 0 ≤ Y := (sum_nonneg fun _ _ => sq_nonneg _).trans hy
  by_cases hz : I.card = 0
  · rw [hz,Nat.cast_zero,zero_mul]
    exact mul_nonneg hY hr
  have hi : 0 < (I.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have h1 : (I.card:ℝ)*c ≤ ∑ j ∈ J, y j*(∑ i ∈ I, x i j) := by
    simp only [mul_sum]
    rw [sum_comm]
    simpa using sum_le_sum hb
  have h2 := sum_mul_sq_le_sq_mul_sq J y (fun j => ∑ i ∈ I, x i j)
  have h3 := (pow_le_pow_left₀ (mul_nonneg hi.le hc.le) h1 2).trans
    (h2.trans (mul_le_mul hy (rows_square I J x he hd ho)
      (sum_nonneg fun _ _ => sq_nonneg _) hY))
  apply le_of_mul_le_mul_left _ hi
  linarith only [h3]

#print axioms row_exceptions

end DecimalFixedPoint.Sieve
