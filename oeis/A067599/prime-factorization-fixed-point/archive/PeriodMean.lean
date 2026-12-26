import PeriodCount

/-! # Uniform error for a signed sum of divisibility tests -/

namespace DecimalFixedPoint.Period
open Finset

theorem hit_mean {A X M : ℕ} (hM : 0 < M) (hx : X.Coprime M) :
    ∃ c : ℝ, ∀ b N : ℕ,
    |(∑ i ∈ range N, if M ∣ A*X^(b+i)+1 then (1:ℝ) else 0) - N*c| < 1 := by
  by_cases h : ∃ t, M ∣ A*X^t+1
  · obtain ⟨t,ht⟩ := h
    obtain ⟨r,hr,he⟩ := one_class hM hx ht
    refine ⟨1/(r:ℝ),fun b N => ?_⟩
    simp_rw [he]
    exact class_error hr t b N
  push Not at h
  exact ⟨0,by simp [h]⟩

theorem sum_error {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (x : ι → ℕ → ℝ)
    (hw : ∀ i ∈ s, |w i| ≤ 1)
    (hx : ∀ i ∈ s, ∀ b N : ℕ, |(∑ j ∈ range N, x i (b+j))-N*c i| < 1) (b N : ℕ) :
    |(∑ j ∈ range N, ∑ i ∈ s, w i*x i (b+j)) - N*∑ i ∈ s, w i*c i| ≤ s.card := by
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (i : ι) (hi : i ∈ s) :
      |(∑ j ∈ range N, w i*x i (b+j))-N*(w i*c i)| ≤ 1 := by
    rw [← mul_sum,mul_left_comm (N:ℝ),← mul_sub,abs_mul]
    exact (mul_le_mul (hw i hi) (hx i hi b N).le (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  simpa using sum_le_sum he

#print axioms hit_mean
#print axioms sum_error

end DecimalFixedPoint.Period
