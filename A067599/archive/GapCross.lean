import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-! # A polynomial vanishing at zero and at a collection of units -/

namespace DecimalFixedPoint.Gap

noncomputable section
open Polynomial

variable {R : Type*} [CommRing R] {A U f : R[X]} {u g j m N : ℕ}

theorem order (h : A^m ∣ f) (j : ℕ) : A^(m-j) ∣ hasseDeriv j f := by
  induction m generalizing f j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ'] at h
    obtain ⟨V,rfl⟩ := h
    rw [mul_assoc,hasseDeriv_mul]
    apply Finset.dvd_sum
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    have hu := ih (dvd_mul_right (A^m) V) ij.2
    by_cases hz : ij.1 = 0
    · rw [hz,hasseDeriv_zero']
      apply dvd_trans (pow_dvd_pow A (show m+1-j ≤ (m-ij.2)+1 by omega))
      rw [pow_succ']
      exact mul_dvd_mul_left _ hu
    apply dvd_mul_of_dvd_right
    exact dvd_trans (pow_dvd_pow A (show m+1-j ≤ m-ij.2 by omega)) hu

def E (j : ℕ) (f : R[X]) := X^j * hasseDeriv j f

theorem digit (i : ℕ) : (E j f).coeff i = i.choose j * f.coeff i := by
  rw [E,coeff_X_pow_mul']
  split
  next h => rw [hasseDeriv_coeff,Nat.sub_add_cancel h]
  next h => rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]

theorem degree : (E j f).natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [digit,coeff_eq_zero_of_natDegree_lt hi,mul_zero]

def cross (j : ℕ) (U f : R[X]) := U * E j f - f * E j U

theorem cross_ne (h : U * hasseDeriv j f ≠ f * hasseDeriv j U) : cross j U f ≠ 0 := by
  have hx : (X : R[X])^j * (U * hasseDeriv j f - f * hasseDeriv j U) = cross j U f := by
    unfold cross E
    ring
  rw [← hx,Ne,mul_left_mem_nonZeroDivisors_eq_zero_iff (monic_X.pow _).mem_nonZeroDivisors]
  exact sub_ne_zero.mpr h

theorem cross_degree (hu : U.natDegree ≤ u) (hf : f.natDegree ≤ N) :
    (cross j U f).natDegree ≤ N+u := by
  apply (natDegree_sub_le ..).trans
  apply max_le
  · rw [add_comm]
    exact (natDegree_mul_le ..).trans (Nat.add_le_add hu (degree.trans hf))
  · exact (natDegree_mul_le ..).trans (Nat.add_le_add hf (degree.trans hu))

theorem cross_zero (h : X^g ∣ f-U) : X^g ∣ cross j U f := by
  have hs : E j (f-U) = E j f - E j U := by rw [E,E,E,map_sub,mul_sub]
  have he : cross j U f = U * E j (f-U) - (f-U) * E j U := by rw [hs,cross]; ring
  rw [he]
  apply dvd_sub _ (dvd_mul_of_dvd_left h _)
  apply dvd_mul_of_dvd_right
  rw [X_pow_dvd_iff]
  intro i hi
  rw [digit,X_pow_dvd_iff.mp h i hi,mul_zero]

theorem cross_order (h : A^m ∣ f) : A^(m-j) ∣ cross j U f := by
  apply dvd_sub
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (order h j) _) _
  · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ (Nat.sub_le m j)) h) _

theorem roots [Nontrivial R] (S : Finset R) (m : R → ℕ)
    (hη : ∀ η ∈ S, IsUnit η) (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsUnit (a-b))
    (ht : ∀ η ∈ S, (X-C η) ^ m η ∣ f)
    (hz : X^g ∣ f-U) (hc : cross j U f ≠ 0) :
    g + ∑ η ∈ S, (m η - j) ≤ (cross j U f).natDegree := by
  let T (η : R) := (X-C η) ^ (m η - j)
  have he (a b : R) (h : IsUnit (a-b)) :
      IsCoprime (X-C a) (X-C b) := isCoprime_X_sub_C_of_isUnit_sub h
  have hp : IsCoprime (X^g) (∏ η ∈ S, T η) := by
    apply IsCoprime.prod_right
    intro η hη'
    have ho := he 0 η (by simpa using (hη _ hη').neg)
    rw [map_zero,sub_zero] at ho
    exact ho.pow
  have hd : X^g * (∏ η ∈ S, T η) ∣ cross j U f := by
    apply hp.mul_dvd (cross_zero hz)
    apply Finset.prod_dvd_of_coprime
    · exact fun a ha b hb hab => (he a b (hs a ha b hb hab)).pow
    · exact fun η hη' => cross_order (ht η hη')
  have hm (η : R) (_ : η ∈ S) : (T η).Monic := (monic_X_sub_C _).pow _
  have hP := monic_prod_of_monic S T hm
  obtain ⟨V,hV⟩ := hd
  have hn : V ≠ 0 := by intro h; rw [h,mul_zero] at hV; exact hc hV
  rw [hV,((monic_X.pow g).mul hP).natDegree_mul' hn,
    (monic_X.pow g).natDegree_mul hP,natDegree_X_pow,natDegree_prod_of_monic _ _ hm]
  apply Nat.le_add_right_of_le
  apply Nat.add_le_add_left
  exact Finset.sum_le_sum fun η _ => by
    unfold T
    rw [(monic_X_sub_C η).natDegree_pow,natDegree_X_sub_C,mul_one]

end
end DecimalFixedPoint.Gap

