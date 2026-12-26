import TripleMesh
import OverlapBlocks

/-! # Charging every occurrence after the two largest valuations -/

namespace DecimalFixedPoint.Triple

open Finset

variable {S : Finset ℕ} {a : ℕ → ℕ} {b : ℕ} {c : ℕ → ℕ → ℕ → ℕ}

/-- Fix one prime. Two rows can be paid from their common upper bound.
A third row costs no more than the allowance for the triple it forms
with the two rows of largest valuation. -/
theorem charge (ha : ∀ i ∈ S, a i ≤ b)
    (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      a k ≤ a i → a k ≤ a j → a k ≤ c i j k) :
    ∑ i ∈ S, a i ≤ 2*b + ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, c i j k := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨i,hi,hmi⟩ := S.exists_max_image a h
  rw [← S.sum_erase_add a hi]
  rcases (S.erase i).eq_empty_or_nonempty with h'|h'
  · rw [h',sum_empty]
    have := ha i hi
    omega
  obtain ⟨j,hj,hmj⟩ := (S.erase i).exists_max_image a h'
  rw [← (S.erase i).sum_erase_add a hj]
  obtain ⟨hji,hjs⟩ := mem_erase.mp hj
  have hsum : ∑ k ∈ (S.erase i).erase j, a k ≤ ∑ k ∈ S, c i j k := by
    apply le_trans _ (sum_le_sum_of_subset (f := c i j)
      ((erase_subset j (S.erase i)).trans (erase_subset i S)))
    apply sum_le_sum
    intro k hk
    obtain ⟨hkj,hki'⟩ := mem_erase.mp hk
    obtain ⟨hki,hks⟩ := mem_erase.mp hki'
    exact hc i hi j hjs k hks hji.symm hki.symm hkj.symm (hmi k hks) (hmj k hki')
  have hJ : ∑ k ∈ S, c i j k ≤ ∑ j' ∈ S, ∑ k ∈ S, c i j' k :=
    single_le_sum (f := fun l => ∑ k ∈ S, c i l k) (fun _ _ => Nat.zero_le _) hjs
  have hI : ∑ j ∈ S, ∑ k ∈ S, c i j k ≤ ∑ i' ∈ S, ∑ j ∈ S, ∑ k ∈ S, c i' j k :=
    single_le_sum (f := fun l => ∑ j ∈ S, ∑ k ∈ S, c l j k) (fun _ _ => Nat.zero_le _) hi
  linarith only [hsum,hJ,hI,ha i hi, ha j hjs]

private theorem valuation_prod {T : Finset ℕ} {F : ℕ → ℕ} (p : ℕ)
    (hp : ∀ i ∈ T, 0 < F i) :
    (T.prod F).factorization p = ∑ i ∈ T, (F i).factorization p := by
  rw [Nat.factorization_prod (fun i hi => (hp i hi).ne'), Finsupp.finsetSum_apply]

/-- The triple bound multiplies once over all ordered triples of rows. -/
theorem charge_prod (ha : ∀ i ∈ S, 0 < a i)
    (hc : ∀ i j k, 0 < c i j k)
    (hd : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      ∀ (p n : ℕ), p.Prime → p^n ∣ a i → p^n ∣ a j → p^n ∣ a k → p^n ∣ c i j k) :
    S.prod a ∣ (S.lcm a)^2 * ∏ i ∈ S, ∏ j ∈ S, ∏ k ∈ S, c i j k := by
  have hL : S.lcm a ≠ 0 := lcm_ne_zero_iff.mpr (fun i hi => (ha i hi).ne')
  have hK (i j : ℕ) : 0 < ∏ k ∈ S, c i j k := prod_pos fun k _ => hc i j k
  have hJ (i : ℕ) : 0 < ∏ j ∈ S, ∏ k ∈ S, c i j k := prod_pos fun j _ => hK i j
  have hI : 0 < ∏ i ∈ S, ∏ j ∈ S, ∏ k ∈ S, c i j k := prod_pos fun i _ => hJ i
  apply (Nat.factorization_le_iff_dvd (prod_pos ha).ne'
    (mul_ne_zero (pow_ne_zero _ hL) hI.ne')).mp
  intro p
  rw [Nat.factorization_mul (pow_ne_zero _ hL) hI.ne',Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,valuation_prod p ha,
      valuation_prod p (fun i _ => hJ i)]
  simp only [valuation_prod p (fun j _ => hK _ j),valuation_prod p (fun k _ => hc _ _ k)]
  apply charge
  · intro i hi
    exact ((Nat.factorization_le_iff_dvd (ha i hi).ne' hL).mpr (dvd_lcm hi)) p
  intro i hi j hj k hk hij hik hjk hki hkj
  by_cases hp : p.Prime
  · exact (hp.pow_dvd_iff_le_factorization (hc i j k).ne').mp
      (hd i hi j hj k hk hij hik hjk _ _ hp
        ((hp.pow_dvd_iff_le_factorization (ha i hi).ne').mpr hki)
        ((hp.pow_dvd_iff_le_factorization (ha j hj).ne').mpr hkj)
        ((hp.pow_dvd_iff_le_factorization (ha k hk).ne').mpr le_rfl))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end DecimalFixedPoint.Triple
