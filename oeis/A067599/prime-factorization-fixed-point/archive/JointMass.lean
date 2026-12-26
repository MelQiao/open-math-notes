import PeriodCost
import Mathlib.Data.Fintype.BigOperators

/-! # Selecting several labels with the same underlying residue -/

namespace DecimalFixedPoint.Sieve

open Finset

variable {ι : Type*} [Fintype ι] {x y : ι → ℝ}

private theorem scalar_loss {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (n : ℕ) :
    1 - c^n ≤ (n:ℝ)*(1-c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih, mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hc hc' (n:=n)))
      (sub_nonneg.mpr hc')]

private theorem scaled_distance (a b : ℝ) (x y : ι → ℝ)
    (hx : ∑ i, x i * x i = 1) (hy : ∑ i, y i * y i = 1) :
    ∑ i, (a*x i-b*y i)^2 = (a-b)^2 + 2*(a*b)*(1-∑ i, x i*y i) := by
  have he (i : ι) : (a*x i-b*y i)^2 =
      a^2*(x i*x i) + b^2*(y i*y i) - 2*(a*b)*(x i*y i) := by ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, hx, hy]
  ring

private theorem tensor_dot (x y : ι → ℝ) (n : ℕ) :
    (∑ f : Fin n → ι, (∏ j, x (f j)) * (∏ j, y (f j))) =
    (∑ i, x i*y i)^n := by
  classical
  have h := Fintype.prod_sum (κ:=fun _ : Fin n => ι) (fun _ i => x i * y i)
  simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] using h.symm

/-- Reusing the same distribution n times increases the squared distance
by at most n, even with a cutoff at a small radius. -/
theorem joint_mass (hx : ∑ i, x i*x i = 1) (hy : ∑ i, y i*y i = 1)
    (hxy : ∀ i, 0 ≤ x i*y i) {r s c : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    ∑ f : Fin n → ι,
      (max (r-c) 0 * (∏ j, x (f j)) - max (s-c) 0 * (∏ j, y (f j)))^2 ≤
      (n:ℝ) * ∑ i, (r*x i - s*y i)^2 := by
  have hd : 0 ≤ ∑ i, x i*y i := sum_nonneg (fun i _ => hxy i)
  have hd' : (∑ i, x i*y i) ≤ 1 := by
    have h := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (1*x i-1*y i))
    rw [scaled_distance 1 1 x y hx hy] at h
    linarith
  have hx' := tensor_dot x x n
  have hy' := tensor_dot y y n
  rw [hx,one_pow] at hx'
  rw [hy,one_pow] at hy'
  rw [scaled_distance _ _ _ _ hx hy, scaled_distance _ _ _ _ hx' hy', tensor_dot]
  have h1 : (max (r-c) 0 - max (s-c) 0)^2 ≤ (r-s)^2 := by
    rw [sq_le_sq, abs_le]
    constructor <;> rcases le_total 0 (r-c) with h|h <;>
      rcases le_total 0 (s-c) with g|g <;>
      simp only [max_eq_left, max_eq_right, h, g] <;>
      linarith [le_abs_self (r-s),neg_le_abs (r-s)]
  have h2 := mul_le_mul (show max (r-c) 0 ≤ r from max_le (by linarith) hr)
    (show max (s-c) 0 ≤ s from max_le (by linarith) hs) (le_max_right _ _) hr
  have h3 := mul_le_mul h2 (scalar_loss hd hd' n)
    (sub_nonneg.mpr (pow_le_one₀ hd hd')) (mul_nonneg hr hs)
  have h4 : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [h1, h3, mul_le_mul_of_nonneg_right h4 (sq_nonneg (r-s))]

end DecimalFixedPoint.Sieve
