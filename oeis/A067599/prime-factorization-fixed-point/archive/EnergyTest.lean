import CappedMass
import WeightedAvoid

/-! # From a positive weighted average to a surviving quotient -/

namespace DecimalFixedPoint.Sieve

open Finset

variable {ι : Type*} {I : Finset ι} {M T : ℕ}
  {k : ι → ℕ} {H : ι → ℝ} {f : ι → ℕ → ℝ}

/-- Use the negative of the test function so that only upper bounds
on the short sums are needed. The weight may have either sign. -/
theorem energy_test {Q : ℕ → ℕ} {P : Finset ℕ} {g : ℕ → ℝ}
    (hM : 0 < M)
    (he : ∀ t, ((hits P (Q t):ℝ)-1)*(g t)^2 = ∑ i ∈ I, f i t)
    (hk : ∀ i ∈ I, k i ∣ M)
    (hf : ∀ i ∈ I, ∀ x y : ℕ, x ≡ y [MOD k i] → f i x = f i y)
    (hb : ∀ i ∈ I, ∀ t, |f i t| ≤ H i)
    (hc : (M:ℝ)*(∑ i ∈ I, 2*k i*H i) <
      (T:ℝ)*(∑ t ∈ range M, (1-(hits P (Q t):ℝ))*(g t)^2)) (s : ℕ) :
    0 < ((range T).filter (fun t => hits P (Q (s+t)) = 0)).card := by
  have ha := sum_le_sum (s := I) (fun i hi =>
    period_cost hM (hk i hi) (hf i hi) (hb i hi) s T)
  simp only [sum_add_distrib,← mul_sum] at ha
  have h1 : (∑ i ∈ I, ∑ t ∈ range M, f i t) =
      -(∑ t ∈ range M, (1-(hits P (Q t):ℝ))*(g t)^2) := by
    rw [sum_comm,← sum_neg_distrib]
    apply sum_congr rfl
    intro t _
    rw [← he,← neg_mul,neg_sub]
  rw [h1] at ha
  have hneg : (M:ℝ)*(∑ i ∈ I, ∑ t ∈ range T, f i (s+t)) < 0 := by
    linarith only [ha,hc]
  rw [sum_comm] at hneg
  by_contra! hn
  apply hneg.not_ge
  apply mul_nonneg (Nat.cast_nonneg _) (sum_nonneg ?_)
  intro t ht
  rw [← he]
  have hp : hits P (Q (s+t)) ≠ 0 := by
    intro h
    exact (card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,h⟩⟩).not_ge hn
  have hh : (1:ℝ) ≤ hits P (Q (s+t)) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  exact mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg _)

end DecimalFixedPoint.Sieve
