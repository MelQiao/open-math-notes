import GapLift
import Mathlib.Algebra.Polynomial.Div

/-! # The number of corrections needed to fill all cyclic residues -/

namespace DecimalFixedPoint.Gap

noncomputable section
open Polynomial

def onesRow (n : ℕ) : (ZMod 4)[X] := ∑ j ∈ Finset.range n, X^j

private theorem ones_coeff {n i : ℕ} (h : i < n) : (onesRow n).coeff i = 1 := by
  rw [onesRow,finsetSum_coeff]
  simp [coeff_X_pow,Finset.mem_range,h]

private theorem eq_zero_short {n : ℕ} (hn : 0 < n) {p : (ZMod 4)[X]}
    (h : X^n - 1 ∣ p) (hp : ∀ i, n ≤ i → p.coeff i = 0) : p = 0 := by
  let _ : Nontrivial (ZMod 4) := ⟨0,1,by decide⟩
  have hm : Monic ((X : (ZMod 4)[X])^n - 1) := by
    simpa using monic_X_pow_sub_C (1 : ZMod 4) hn.ne'
  have hd : natDegree ((X : (ZMod 4)[X])^n - 1) = n := by
    simpa using (natDegree_X_pow_sub_C (r := (1 : ZMod 4)) (n := n))
  have hb : p.natDegree ≤ n-1 := natDegree_le_iff_coeff_eq_zero.mpr
    (fun i hi => hp i (by omega))
  have hh : p.degree < Polynomial.degree ((X : (ZMod 4)[X])^n - 1) := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega : p.natDegree < n))
  exact ((modByMonic_eq_self_iff hm).mpr hh).symm.trans
    ((modByMonic_eq_zero_iff_dvd hm).mpr h)

private theorem fold_power (n j : ℕ) :
    (X : (ZMod 4)[X])^n-1 ∣ X^j - X^(j%n) := by
  have hv := geom_sum_mul ((X : (ZMod 4)[X])^n) (j/n)
  rw [← pow_mul] at hv
  have he : (X : (ZMod 4)[X])^j - X^(j%n) =
      X^(j%n) * (X^(n*(j/n))-1) := by
    rw [mul_sub,mul_one,← pow_add,Nat.mod_add_div]
  rw [he,← hv]
  exact dvd_mul_of_dvd_right (dvd_mul_left ..) _

/-- Every residue must occur in the support, regardless of cancellation
between high-degree coefficients within a residue class. -/
theorem cyclic_cost {n : ℕ} (hn : 0 < n) (U : (ZMod 4)[X])
    (h : X^n-1 ∣ U+C 2*onesRow n) : n ≤ U.support.card := by
  let W := ∑ j ∈ U.support, C (U.coeff j) * X^(j%n)
  have hf : X^n-1 ∣ U-W := by
    unfold W
    conv_rhs => lhs; rw [U.as_sum_support_C_mul_X_pow]
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (fold_power ..) _
  have hz : W+C 2*onesRow n = 0 := by
    apply eq_zero_short hn
    · convert dvd_sub h hf using 1
      ring
    intro i hi
    rw [coeff_add,coeff_C_mul]
    have h1 : W.coeff i = 0 := by
      unfold W
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j _
      rw [coeff_C_mul_X_pow,if_neg (by have := Nat.mod_lt j hn; omega)]
    rw [h1,zero_add,onesRow,finsetSum_coeff,Finset.sum_eq_zero, mul_zero]
    intro j hj
    rw [coeff_X_pow,if_neg (by have := Finset.mem_range.mp hj; omega)]
  have hs : Finset.range n ⊆ U.support.image (fun i => i%n) := by
    intro i hi
    by_contra hh
    have he : W.coeff i = 0 := by
      unfold W
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      rw [coeff_C_mul_X_pow,if_neg (fun e => hh (Finset.mem_image.mpr ⟨j,hj,e.symm⟩))]
    have ht := congrArg (fun p : (ZMod 4)[X] => p.coeff i) hz
    change (W+C 2*onesRow n).coeff i = (0 : (ZMod 4)[X]).coeff i at ht
    rw [coeff_add,he,zero_add,coeff_C_mul,ones_coeff (Finset.mem_range.mp hi),
      mul_one,coeff_zero] at ht
    exact (by decide : (2 : ZMod 4) ≠ 0) ht
  simpa using (Finset.card_le_card hs).trans Finset.card_image_le

#print axioms cyclic_cost

end
end DecimalFixedPoint.Gap
