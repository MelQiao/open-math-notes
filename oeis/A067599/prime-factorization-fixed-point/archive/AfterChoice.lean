import PeriodCost

/-! # Bounding new losses conditionally on the initial coordinates -/

namespace DecimalFixedPoint.Sieve

open Finset

variable {ι κ τ : Type*}

/-- The first coordinate has mass η before the intermediate restrictions.
The intermediate distribution μ can depend arbitrarily on this coordinate.
The new events may overlap, and μ need not be normalized. -/
theorem after_choice (I : Finset ι) (J : Finset κ) (P : Finset τ)
    (η : ι → ℝ) (μ : ι → κ → ℝ) (hit : ι → κ → τ → Prop)
    [∀ i j p, Decidable (hit i j p)]
    (b : ι → τ → ℝ) (E : ℝ) (hn : ∀ i ∈ I, 0 ≤ η i)
    (hm : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ μ i j)
    (ht : ∀ i ∈ I, ∀ p ∈ P,
      ∑ j ∈ J, (if hit i j p then μ i j else 0) ≤ η i * b i p)
    (hb : ∀ i ∈ I, ∑ p ∈ P, b i p ≤ E) :
    (∑ i ∈ I, ∑ j ∈ J, μ i j) - E * ∑ i ∈ I, η i ≤
      ∑ i ∈ I, ∑ j ∈ J, if ∃ p ∈ P, hit i j p then 0 else μ i j := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hu := sum_le_sum (ht i hi)
  rw [sum_comm, ← mul_sum] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left (hb i hi) (hn i hi))
  rw [mul_comm E]
  apply le_trans (sub_le_sub_left hv _)
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  split
  next h =>
    obtain ⟨p,hp,h⟩ := h
    have he := single_le_sum (s := P)
      (f := fun q => if hit i j q then μ i j else 0)
      (fun q _ => by split <;> simp [hm i hi j hj]) hp
    exact sub_nonpos.mpr (by simpa only [if_pos h] using he)
  next =>
    exact sub_le_self _ (sum_nonneg fun p _ => by split <;> simp [hm i hi j hj])

#print axioms after_choice

end DecimalFixedPoint.Sieve
