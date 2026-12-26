import FourthLocal

/-! # A density bound in every short block of the progression -/

namespace DecimalFixedPoint.Sieve

open Finset

variable {ι : Type*} {I : Finset ι} {M T : ℕ}
  {k : ι → ℕ} {H : ι → ℝ} {f : ι → ℕ → ℝ}

def fourth_cost (a : ℝ) (w : ℕ) (x y : ℝ) : ℝ :=
  ((w:ℝ)-1)*x^2 + 2*(x-y)^2 + a*y^4

/-- The first three bounds concern one whole period. The cost of the
periodic expansion controls the loss when moving to the given length T.
No restriction on the initial position of the block is needed. -/
theorem fourth_count {P : Finset ℕ} {Q : ℕ → ℕ} {x y : ℕ → ℝ} {a δ : ℝ}
    (hM : 0 < M) (ha : 0 ≤ a)
    (h1 : ∑ t ∈ range M, (1-(hits P (Q t):ℝ))*(x t)^2 ≥ 4*δ*M)
    (h2 : ∑ t ∈ range M, (x t-y t)^2 ≤ δ*M/2)
    (h4 : a*(∑ t ∈ range M, (y t)^4) ≤ δ*M)
    (he : ∀ t, fourth_cost a (hits P (Q t)) (x t) (y t) = ∑ i ∈ I, f i t)
    (hk : ∀ i ∈ I, k i ∣ M)
    (hf : ∀ i ∈ I, ∀ r s : ℕ, r ≡ s [MOD k i] → f i r = f i s)
    (hb : ∀ i ∈ I, ∀ t, |f i t| ≤ H i)
    (hc : ∑ i ∈ I, 2*(k i:ℝ)*H i ≤ δ*T) (s : ℕ) :
    a*δ*T ≤ ((range T).filter (fun t => hits P (Q (s+t)) = 0)).card := by
  let v := fun t => fourth_cost a (hits P (Q t)) (x t) (y t)
  have hv : ∑ t ∈ range M, v t ≤ -2*δ*M := by
    have hv' (t : ℕ) : v t = -((1-(hits P (Q t):ℝ))*(x t)^2) +
        2*(x t-y t)^2 + a*(y t)^4 := by
      simp only [v,fourth_cost,← neg_mul,neg_sub]
    simp only [hv', sum_add_distrib,sum_neg_distrib,← mul_sum]
    linarith only [h1,h2,h4]
  have ht : ∑ t ∈ range T, v (s+t) ≤ -δ*T := by
    have h := sum_le_sum (s := I) (fun i hi =>
      period_cost hM (hk i hi) (hf i hi) (hb i hi) s T)
    simp only [sum_add_distrib, ← mul_sum] at h
    rw [sum_comm, sum_comm (s := I) (t := range M)] at h
    simp only [← he] at h
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hM)
    unfold v at *
    linarith only [h, mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) T),
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) M)]
  have hp (t : ℕ) : -a*v t ≤ if hits P (Q t) = 0 then 1 else 0 := by
    unfold v fourth_cost
    linarith only [fourth_indicator ha (hits P (Q t)) (x t) (y t)]
  have hs := sum_le_sum (s := range T) (fun t _ => hp (s+t))
  simp only [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left ht ha]

end DecimalFixedPoint.Sieve
