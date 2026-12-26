import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Certificates for the length of an integer polynomial -/

namespace DecimalFixedPoint.PolyTail

noncomputable section

open Polynomial Finset

/-- The polynomial has integer coefficients with sum of absolute values
at most B. Working over the reals keeps the analytic identities literal. -/
inductive Cap : ℝ[X] → ℝ → Prop
  | atom (z : ℤ) (i : ℕ) : Cap (C (z:ℝ)*X^i) |(z:ℝ)|
  | add {p q : ℝ[X]} {B H : ℝ} : Cap p B → Cap q H → Cap (p+q) (B+H)
  | raise {p : ℝ[X]} {B H : ℝ} : Cap p B → B ≤ H → Cap p H

variable {p q : ℝ[X]} {B H x : ℝ} {i j : ℕ}

theorem Cap.nonneg (hp : Cap p B) : 0 ≤ B := by
  induction hp with
  | atom => exact abs_nonneg _
  | add _ _ ih ih' => exact add_nonneg ih ih'
  | raise _ h ih => exact ih.trans h

theorem Cap.whole (hp : Cap p B) (i : ℕ) : ∃ z : ℤ, p.coeff i = z := by
  induction hp with
  | atom z j =>
    rw [coeff_C_mul_X_pow]
    split
    · exact ⟨z,rfl⟩
    · exact ⟨0,by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := ih'
    exact ⟨z+w,by rw [coeff_add,hz,hw,Int.cast_add]⟩
  | raise _ _ ih => exact ih

theorem Cap.sum_le (hp : Cap p B) (s : Finset ℕ) : ∑ i ∈ s, |p.coeff i| ≤ B := by
  induction hp with
  | atom z j =>
    simp only [coeff_C_mul_X_pow,apply_ite abs,abs_zero,sum_ite_eq']
    split
    · exact le_rfl
    · exact abs_nonneg _
  | add _ _ ih ih' =>
    apply le_trans _ (add_le_add ih ih')
    rw [← Finset.sum_add_distrib]
    exact sum_le_sum (fun i _ => by rw [coeff_add];exact abs_add_le _ _)
  | raise _ h ih => exact ih.trans h

theorem Cap.bound (hp : Cap p B) (i : ℕ) : |p.coeff i| ≤ B := by
  simpa using hp.sum_le {i}

theorem Cap.mul (hp : Cap p B) (hq : Cap q H) : Cap (p*q) (B*H) := by
  induction hp with
  | add _ _ ih ih' =>
    rw [add_mul,add_mul]
    exact ih.add ih'
  | raise _ h ih => exact ih.raise (mul_le_mul_of_nonneg_right h hq.nonneg)
  | atom z i =>
    induction hq with
    | atom w j =>
      have ht := Cap.atom (z*w) (i+j)
      rw [Int.cast_mul,abs_mul,map_mul,pow_add] at ht
      rw [mul_mul_mul_comm]
      exact ht
    | add _ _ ih ih' =>
      rw [mul_add,mul_add]
      exact ih.add ih'
    | raise _ h ih => exact ih.raise (mul_le_mul_of_nonneg_left h (abs_nonneg _))

theorem Cap.integer (z : ℤ) : Cap (C (z:ℝ)) |(z:ℝ)| := by
  simpa using Cap.atom z 0

theorem Cap.nat (n : ℕ) : Cap (C (n:ℝ)) n := by
  simpa using Cap.integer n

theorem Cap.zero : Cap (0:ℝ[X]) 0 := by simpa using Cap.nat 0

theorem Cap.pow (i : ℕ) : Cap (X^i : ℝ[X]) 1 := by simpa using Cap.atom 1 i

theorem Cap.neg (hp : Cap p B) : Cap (-p) B := by
  simpa using (Cap.integer (-1)).mul hp

theorem Cap.sub (hp : Cap p B) (hq : Cap q H) : Cap (p-q) (B+H) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem Cap.constant (hp : Cap p B) (j : ℕ) : Cap (C (p.coeff j)) B := by
  obtain ⟨z,hz⟩ := hp.whole j
  rw [hz]
  exact (Cap.integer z).raise (hz ▸ hp.bound j)

theorem abs_integer {z : ℤ} (hz : (z:ℝ) ≠ 0) : 1 ≤ |(z:ℝ)| := by
  have hn : z ≠ 0 := by exact_mod_cast hz
  have ha : 1 ≤ |z| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
  exact_mod_cast ha

theorem Cap.eval_partial (hp : Cap p B) (hx : 1 ≤ x)
    (hi : i ≤ j+1) : |∑ k ∈ range i, p.coeff k*x^k| ≤ B*x^j := by
  have hx' := zero_le_one.trans hx
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  apply le_trans _ (mul_le_mul_of_nonneg_right (hp.sum_le (range i)) (pow_nonneg hx' _))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro k hk
  rw [abs_mul,abs_of_nonneg (pow_nonneg hx' _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact pow_le_pow_right₀ hx (by have := mem_range.mp hk;omega)

theorem Cap.upper (hp : Cap p B) (hx : 1 ≤ x) : |p.eval x| ≤ B*x^p.natDegree := by
  rw [eval_eq_sum_range]
  exact hp.eval_partial hx le_rfl

theorem Cap.lower (hp : Cap p B) (hn : p ≠ 0) (hx : 1 ≤ x) (hs : 2*B < x) :
    x^p.natDegree < 2*|p.eval x| := by
  obtain ⟨z,hz⟩ := hp.whole p.natDegree
  have hl : 1 ≤ |p.coeff p.natDegree| := by
    rw [hz]
    apply abs_integer
    rw [← hz]
    exact leadingCoeff_ne_zero.mpr hn
  have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [eval_eq_sum_range,Finset.sum_range_succ]
  cases he : p.natDegree with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,mul_one]
    rw [he] at hl
    linarith
  | succ j =>
    have hu := hp.eval_partial (i := j+1) (j := j) hx le_rfl
    have hv := mul_lt_mul_of_pos_right hs (pow_pos hx' j)
    rw [he] at hl
    have ht := mul_le_mul_of_nonneg_right hl (pow_pos hx' (j+1)).le
    rw [one_mul] at ht
    have hk := abs_sub_le (p.coeff (j+1)*x^(j+1)+∑ k ∈ range (j+1), p.coeff k*x^k)
      0 (∑ k ∈ range (j+1), p.coeff k*x^k)
    rw [sub_zero,zero_sub,abs_neg,add_sub_cancel_right,add_comm (p.coeff _ * _),abs_mul,
      abs_of_pos (pow_pos hx' _)] at hk
    rw [pow_succ] at ht hk ⊢
    linarith only [hu,hv,ht,hk]

end

end DecimalFixedPoint.PolyTail

