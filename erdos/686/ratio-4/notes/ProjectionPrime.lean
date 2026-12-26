import Erdos686.ProjectionLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An elementary Chebyshev estimate with an explicit threshold

The four denominators 2, 3, 5, 30 bound the contribution from prime
powers in (k/6,k]. Both factorial estimates follow from log x ≤ x - 1.
-/

noncomputable section
open Finset

namespace Erdos686.Projection

private lemma coefficient (a : ℕ) :
    ((if 1 ≤ a then 1 else 0) : ℝ) - (if 6 ≤ a then 1 else 0) ≤
    (a:ℝ) - ↑(a/2) - ↑(a/3) - ↑(a/5) + ↑(a/30) := by
  have e : (if 1 ≤ a then 1 else 0) + a/2 + a/3 + a/5 ≤
      a + a/30 + (if 6 ≤ a then 1 else 0) := by
    have r : a % 30 < 30 := Nat.mod_lt _ (by decide)
    have t := Nat.mod_add_div a 30
    interval_cases (a % 30) <;> split_ifs <;> omega
  have er : ((if 1 ≤ a then 1 else 0) : ℝ) + ↑(a/2) + ↑(a/3) + ↑(a/5) ≤
      (a:ℝ) + ↑(a/30) + (if 6 ≤ a then 1 else 0) := by exact_mod_cast e
  linarith only [er]

private lemma first_sixth {N k : ℕ} (hk : k ≤ N) :
    psi N k - psi N (k/6) ≤ fact k - fact (k/2) - fact (k/3) - fact (k/5) + fact (k/30) := by
  unfold psi
  rw [← tally_floor hk, ← tally_floor (by omega : k/2 ≤ N),
    ← tally_floor (by omega : k/3 ≤ N),
    ← tally_floor (by omega : k/5 ≤ N), ← tally_floor (by omega : k/30 ≤ N), ← tally_sub,
    ← tally_sub, ← tally_sub, ← tally_sub, ← tally_add]
  apply tally_mono
  intro q hq
  have h1 : 1 ≤ k/q ↔ q ≤ k := by rw [Nat.le_div_iff_mul_le hq, one_mul]
  have h6 : 6 ≤ k/q ↔ q ≤ k/6 := by
    rw [Nat.le_div_iff_mul_le hq, Nat.le_div_iff_mul_le (by decide : 0 < 6), mul_comm 6]
  have sw (d : ℕ) : k/d/q = k/q/d := by
    rw [Nat.div_div_eq_div_mul, mul_comm d, Nat.div_div_eq_div_mul]
  simp only [sw 2, sw 3, sw 5, sw 30, ← h1, ← h6]
  exact coefficient _

lemma log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (Real.log y - Real.log x) ≤ y - x := by
  rw [← Real.log_div hy.ne' hx.ne']
  calc
    _ ≤ x * (y/x - 1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by positivity)) hx.le
    _ = y - x := by field_simp

lemma fact_bounds {k : ℕ} (hk : 1 ≤ k) :
    k * Real.log k - (k : ℝ) + 1 ≤ fact k ∧
    fact k ≤ k * Real.log k - (k : ℝ) + 1 + Real.log k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [fact]
  | succ k hk ih =>
    have hp : (0:ℝ) < k := by exact_mod_cast hk
    have hs : (0:ℝ) < k + 1 := by positivity
    have e : fact (k+1) = Real.log (k+1 : ℝ) + fact k := by
      unfold fact
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul hs.ne' (by positivity)]
    rw [e, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith only [ih.1, log_tangent hp hs]
    · linarith only [ih.2, log_tangent hs hp]


private lemma interpolate {m : ℕ} {x y : ℝ} (hm : 1 ≤ m)
    (hl : m ≤ x) (hu : x ≤ m + 1) (hy : x ≤ y) :
    |fact m - (x*Real.log x-x)| ≤ 1 + Real.log y := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := lt_of_lt_of_le zero_lt_one hm'
  have hx := hp.trans_le hl
  have h₁ := Real.log_nonneg hm'
  have h₂ := Real.log_nonneg (hm'.trans hl)
  have h₃ := Real.log_le_log hx hy
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [(fact_bounds hm).2, log_tangent hx hp, Real.log_le_log hp (hl.trans hy),
      mul_nonneg (sub_nonneg.mpr hl) h₁]
  · linarith only [(fact_bounds hm).1, log_tangent hp hx, h₃, mul_le_mul_of_nonneg_right hu h₂]

private def smooth (k d : ℝ) : ℝ := k/d * (Real.log k - Real.log d) - k/d

private lemma fact_error {k d : ℕ} (hd : 0 < d) (hk : d ≤ k) :
    |fact (k/d) - smooth k d| ≤ 1 + Real.log k := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (0:ℝ) < k := by exact_mod_cast hd.trans_le hk
  unfold smooth
  rw [← Real.log_div hk'.ne' (by positivity)]
  apply interpolate (Nat.one_le_div_iff hd |>.mpr hk) Nat.cast_div_le
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
    exact_mod_cast (show k ≤ (k/d+1)*d by
      rw [mul_comm]
      exact (Nat.lt_mul_div_succ _ hd).le)
  · exact div_le_self hk'.le hd'

private lemma factorial_combination {k : ℕ} (hk : 30 ≤ k) :
    fact k - fact (k/2) - fact (k/3) - fact (k/5) + fact (k/30) ≤
      0.922 * k + 5 * (1 + Real.log k) := by
  have err (d : ℕ) (hd : 0 < d) (h : d ≤ k) := abs_sub_le_iff.mp (fact_error hd h)
  have h₁ := (err 1 (by decide) (by omega)).1
  have h₂ := (err 2 (by decide) (by omega)).2
  have h₃ := (err 3 (by decide) (by omega)).2
  have h₅ := (err 5 (by decide) (by omega)).2
  have h₆ := (err 30 (by decide) hk).1
  have lg : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    norm_num [← Real.log_mul]
  have e : Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30 ≤ 0.922 := by
    linarith only [lg, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  norm_num [smooth] at h₁ h₂ h₃ h₅ h₆
  linarith only [h₁,h₂,h₃,h₅,h₆, mul_le_mul_of_nonneg_right e (Nat.cast_nonneg k)]

private lemma small {N k : ℕ} (hk : k ≤ N) (hs : k < 30) : psi N k ≤ 200 := by
  have h : psi N k ≤ fact k := by
    rw [← tally_floor hk]
    apply tally_mono
    intro q hq
    split
    · next he => exact_mod_cast (Nat.one_le_div_iff hq).mpr he
    · exact Nat.cast_nonneg _
  refine le_trans h ?_
  by_cases hz : k = 0
  · norm_num [hz, fact]
  have hk' : (0:ℝ) < k := by positivity
  have hh : (k:ℝ) < 30 := by exact_mod_cast hs
  have hu : Real.log k ≤ 4 := by
    have t := Real.log_le_log hk' (show (k:ℝ) ≤ 2^5 by linarith only [hh])
    rw [Real.log_pow] at t
    norm_num at t
    linarith only [t, Real.log_two_lt_d9]
  linarith only [hh, hu, (fact_bounds (by omega : 1 ≤ k)).2, mul_le_mul_of_nonneg_left hu hk'.le]

private lemma shrink {k : ℕ} (hk : 30 ≤ k) :
    2 * (1 + Real.log ↑(k/6))^2 + 5 * (1 + Real.log k) ≤ 2 * (1 + Real.log k)^2 := by
  have a : (5:ℝ) ≤ ↑(k/6 : ℕ) := by exact_mod_cast (show 5 ≤ k/6 by omega)
  have b : (0:ℝ) < ↑(k/6 : ℕ) := by linarith only [a]
  have c : (↑(k/6 : ℕ) : ℝ)*6 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 6
  have h := Real.log_le_log (by positivity) c
  rw [Real.log_mul b.ne' (by norm_num),
    show Real.log 6 = Real.log 2 + Real.log 3 by norm_num [← Real.log_mul]] at h
  have h1 : 1 ≤ Real.log ↑(k/6 : ℕ) := by
    linarith only [Real.log_le_log (by norm_num) a, Real.log_five_gt_d9]
  have h2 : Real.log ↑(k/6 : ℕ) + 1.78 ≤ Real.log k := by
    linarith only [h, Real.log_two_gt_d9, Real.log_three_gt_d9]
  have he := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ 1 + Real.log ↑(k/6 : ℕ) - 1.78 + (1 + Real.log k) by linarith only [h1,h2])
  linarith only [he,h1,h2]

private lemma chebyshev {N k : ℕ} (hk : k ≤ N) :
    psi N k ≤ 1.1064 * k + 2 * (1 + Real.log k)^2 + 200 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hl : k < 30
    · exact le_trans (small hk hl) (le_add_of_nonneg_left (by positivity))
    have h₆ : (↑(k/6 : ℕ) : ℝ)*6 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 6
    have hs := not_lt.mp hl
    linarith only [first_sixth hk, factorial_combination hs, h₆, shrink hs,
      ih (k/6) (by omega) (by omega)]

lemma log_sqrt_bound {x : ℝ} (hx : 1000000 ≤ x) : Real.log x ≤ 0.016 * Real.sqrt x := by
  have hx' : 0 < x := by linarith only [hx]
  have h : 1000 ≤ Real.sqrt x := by
    nlinarith only [Real.sq_sqrt hx'.le, Real.sqrt_nonneg x, hx]
  have t := log_tangent (by norm_num : (0:ℝ) < 1000) (Real.sqrt_pos.mpr hx')
  rw [Real.log_sqrt hx'.le] at t
  have u := Real.log_le_log (by norm_num : (0:ℝ) < 1000) (by norm_num : (1000:ℝ) ≤ 2^10)
  rw [Real.log_pow] at u
  norm_num at u
  linarith only [t, u, h, Real.log_two_lt_d9]

theorem psi_bound {N k : ℕ} (hk : k ≤ N) (hl : 1000000 ≤ k) : psi N k ≤ 1.11 * k := by
  have hx : 1000000 ≤ (k:ℝ) := by exact_mod_cast hl
  have hx' : 0 ≤ (k:ℝ) := by positivity
  have h : 1000 ≤ Real.sqrt k := by
    nlinarith only [Real.sq_sqrt hx', Real.sqrt_nonneg (k:ℝ), hx]
  have h₁ : 1 + Real.log k ≤ 0.017 * Real.sqrt k := by linarith only [log_sqrt_bound hx, h]
  have h₂ := pow_le_pow_left₀
    (show 0 ≤ 1 + Real.log k from add_nonneg zero_le_one
      (Real.log_nonneg (by linarith only [hx]))) h₁ 2
  linarith only [chebyshev hk, h₂, Real.sq_sqrt hx', hx]

end Erdos686.Projection
