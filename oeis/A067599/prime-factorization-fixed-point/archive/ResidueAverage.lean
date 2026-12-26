import PeriodCost
import Mathlib.Data.Fintype.BigOperators

/-! # Separable changes of an exponent preserve an exact progression average -/

namespace DecimalFixedPoint.Sieve

open Finset
variable {R : Type*} [CommRing R] [Fintype R]

private theorem translate_sum (f : R → ℝ) (b : R) :
    ∑ a : R, f (a+b) = ∑ a : R, f a :=
  Equiv.sum_comp (Equiv.addRight b) f

/-- The output is always in the selected residue class, and the correction
is constant under translations along that progression. This is sufficient
for uniformity, even when the step is a zero divisor. -/
theorem progression_mean (s H : R) (f : R → R) (w : R → ℝ)
    (hs : ∀ a, H ∣ f a-s)
    (ht : ∀ a b, f (a+H*b) = f a + H*b) :
    ∑ a : R, w (f a) = ∑ b : R, w (s+H*b) := by
  have h1 (b : R) : ∑ a : R, w (f a+H*b) = ∑ a : R, w (f a) := by
    simp_rw [← ht]
    exact translate_sum (fun a => w (f a)) _
  have h2 (a : R) : ∑ b : R, w (f a+H*b) = ∑ b : R, w (s+H*b) := by
    obtain ⟨c,hc⟩ := hs a
    have he (b : R) : f a+H*b=s+H*(b+c) := by
      rw [sub_eq_iff_eq_add.mp hc]
      ring
    simp_rw [he]
    exact translate_sum (fun b => w (s+H*b)) c
  have hm : ∑ b : R, ∑ a : R, w (f a+H*b) = ∑ a : R, ∑ b : R, w (f a+H*b) :=
    sum_comm
  simp only [h1,h2,sum_const,card_univ,nsmul_eq_mul] at hm
  exact mul_left_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := R)).ne') hm

/-- Each marked prime may contribute its own local correction.
The mean does not require solving for their joint discrete logarithm. -/
theorem correction_mean {ι : Type*} (I : Finset ι) (s H : R)
    (c : ι → R → R) (w : R → ℝ)
    (hs : ∀ a, H ∣ (a+∑ i ∈ I, c i a)-s)
    (ht : ∀ i ∈ I, ∀ a b, c i (a+H*b) = c i a) :
    ∑ a : R, w (a+∑ i ∈ I, c i a) = ∑ b : R, w (s+H*b) := by
  apply progression_mean s H (fun a => a+∑ i ∈ I, c i a) w hs
  intro a b
  rw [sum_congr rfl (fun i hi => ht i hi a b)]
  exact add_right_comm ..

#print axioms correction_mean

end DecimalFixedPoint.Sieve
