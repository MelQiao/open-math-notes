import Erdos686.ProjectionPrime

/-!
# Explicit growth of the first entry in the ratio-four problem

The two projections give a lower bound of k^((5 + √3)/2) / 32 for n+1
once k ≥ 2^22. In particular n < 2^86 forces k ≤ 138694916.
-/

noncomputable section
open Finset

namespace Erdos686
namespace Projection

private lemma product_eq (n k : ℕ) :
    ∏ i ∈ Icc 1 k, (n + i) = ∏ x ∈ block n k, x := by
  apply prod_bij (fun i _ => n+i)
  · intro i hi
    obtain ⟨_,_⟩ := mem_Icc.mp hi
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · exact fun _ _ _ _ h => Nat.add_left_cancel h
  · intro x hx
    obtain ⟨_,_⟩ := mem_Ioc.mp hx
    exact ⟨x-n, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · exact fun _ _ => rfl

private lemma factor_pos (n : ℕ) {k i : ℕ} (hi : i ∈ Icc 1 k) : (0:ℝ) < ↑(n+i) := by
  obtain ⟨_,_⟩ := mem_Icc.mp hi
  exact_mod_cast (show 0 < n+i by omega)

private lemma ratio_log {n m k : ℕ} (hm : n+k ≤ m)
    (h : 4 * (∏ i ∈ Icc 1 k, (n+i)) = ∏ i ∈ Icc 1 k, (m+i)) :
    (k:ℝ) * ↑(m-n) ≤ (↑(m+k):ℝ) * Real.log 4 := by
  have e : (4:ℝ) * (∏ i ∈ Icc 1 k, (↑(n+i):ℝ)) = ∏ i ∈ Icc 1 k, (↑(m+i):ℝ) := by
    exact_mod_cast h
  have lp := congrArg Real.log e
  rw [Real.log_mul (by norm_num) (prod_pos (fun _ hi => factor_pos n hi)).ne',
    Real.log_prod (fun _ hi => (factor_pos n hi).ne'),
    Real.log_prod (fun _ hi => (factor_pos m hi).ne')] at lp
  have cmp (i : ℕ) (hi : i ∈ Icc 1 k) :
      (↑(m-n):ℝ) ≤ (↑(m+k):ℝ) * (Real.log ↑(m+i) - Real.log ↑(n+i)) := by
    have he := log_tangent (factor_pos m hi) (factor_pos n hi)
    have ht := Real.log_le_log (factor_pos n hi)
      (show (↑(n+i):ℝ) ≤ ↑(m+i) by exact_mod_cast (show n+i ≤ m+i by omega))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (↑(m+i):ℝ) ≤ ↑(m+k) by exact_mod_cast Nat.add_le_add_left (mem_Icc.mp hi).2 m)
      (sub_nonneg.mpr ht))
    rw [Nat.cast_sub (by omega : n ≤ m)]
    push_cast at he ⊢
    linarith only [he]
  have b := sum_le_sum cmp
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_sum,
    sum_sub_distrib, ← lp, add_sub_cancel_right] at b
  exact b

private lemma separation {n m k : ℕ} (hk : 2^22 ≤ k) (hm : n+k ≤ m)
    (h : 4 * (∏ i ∈ Icc 1 k, (n+i)) = ∏ i ∈ Icc 1 k, (m+i)) :
    Real.log ↑(m-n) ≤ Real.log (n+1 : ℝ) - Real.log k + 0.328 ∧
    Real.log ↑(n+m+k+1) ≤ Real.log (n+1 : ℝ) + 0.694 := by
  have hl : (4194304:ℝ) ≤ k := by exact_mod_cast (show 4194304 ≤ k by omega)
  have hn : (n:ℝ) + k ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < k := by linarith only [hl]
  have hd : (0:ℝ) < ↑(m-n) := by exact_mod_cast (show 0 < m-n by omega)
  have he := ratio_log hm h
  rw [Real.log_four_eq, Nat.cast_add, Nat.cast_sub (by omega : n ≤ m)] at he
  have hd' : 0 ≤ (m:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast (show n ≤ m by omega))
  have a : (k:ℝ) * ↑(m-n) ≤ 1.388 * (n+1 : ℝ) := by
    rw [Nat.cast_sub (by omega : n ≤ m)]
    linarith only [he, hn, mul_le_mul_of_nonneg_right hl hd',
      mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (by positivity : (0:ℝ) ≤ m+k),
      Nat.cast_nonneg (α := ℝ) n]
  have b : (↑(n+m+k+1):ℝ) ≤ 2.0001 * (n+1 : ℝ) := by
    rw [Nat.cast_sub (by omega : n ≤ m)] at a
    push_cast
    linarith only [a, hn, mul_le_mul_of_nonneg_right hl hd', Nat.cast_nonneg (α := ℝ) n]
  constructor
  · have hlog := Real.log_le_log (mul_pos hp hd) a
    rw [Real.log_mul hp.ne' hd.ne', Real.log_mul (by norm_num) (by positivity)] at hlog
    have hu := log_tangent (by norm_num : (0:ℝ) < 25/18) (by norm_num : (0:ℝ) < 1.388)
    rw [show Real.log (25/18) = 2*Real.log 5 - (Real.log 2 + 2*Real.log 3) by
      rw [show (25:ℝ) / 18 = 5^2 / (2*3^2) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      norm_num] at hu
    linarith only [hlog, hu, Real.log_five_lt_d9, Real.log_two_gt_d9, Real.log_three_gt_d9]
  · have hlog := Real.log_le_log (by positivity) b
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    linarith only [hlog, Real.log_two_lt_d9,
      log_tangent (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 2.0001)]


private lemma saving_total {N k : ℕ} (hk : 2^22 ≤ k) (hN : k ≤ N) :
    k * (Real.log k - 2.369) ≤ fact k - (psi N k + 2/5 * psi N (k/2) + 1/10 * psi N (k/3)) := by
  have h₂ : (↑(k/2 : ℕ):ℝ)*2 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 2
  have h₃ : (↑(k/3 : ℕ):ℝ)*3 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 3
  linarith only [(fact_bounds (by omega : 1 ≤ k)).1, psi_bound hN (by omega), h₂, h₃,
    psi_bound (by omega : k/2 ≤ N) (by omega), psi_bound (by omega : k/3 ≤ N) (by omega)]

private lemma combine {x H : ℝ} (hx : 4194304 ≤ x)
    (h : 8/3 * x^3 * H + x^2 * (2 * (root3-1) * (x * (Real.log x-2.369))) ≤
      (2*(root3*x)^3/3+x)*(H-Real.log x+0.328) + (2*x^3/3+x)*(H+0.694) +
      2*x^2*Real.log 4) :
    (5 + root3)/2 * Real.log x < H + 5 * Real.log 2 := by
  have hx' : 0 < x := by linarith only [hx]
  have hr : 0 < root3-1 := by linarith only [root_bounds.1]
  by_cases hm : 4 * Real.log x ≤ H
  · linarith only [hm, Real.log_two_gt_d9, Real.log_nonneg (by linarith only [hx] : 1 ≤ x),
      mul_le_mul_of_nonneg_right root_bounds.2 (Real.log_nonneg (by linarith only [hx] : 1 ≤ x))]
  have error : x*(2*H-Real.log x+1.022) + 2*x^2*Real.log 4 ≤ 0.00004*x^3 := by
    rw [Real.log_four_eq]
    have he : 2*H - Real.log x + 1.022 ≤ 8*x := by
      linarith only [hm, hx, Real.log_le_sub_one_of_pos hx']
    linarith only [mul_le_mul_of_nonneg_left he hx'.le,
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (sq_nonneg x),
      mul_le_mul_of_nonneg_left hx (sq_nonneg x), sq_nonneg x]
  have hr3 : root3^3 = 3*root3 := by rw [pow_succ, root_sq]
  rw [mul_pow, hr3] at h
  have e : 2 * (root3-1) * (Real.log x-2.369) + 2*root3*Real.log x ≤
      2 * (root3-1) * H + 2*root3*0.328 + 2/3*0.694 + 0.00004 := by
    apply le_of_mul_le_mul_left _ (pow_pos hx' 3)
    linarith only [h,error]
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith only [e, root_bounds.1, root_bounds.2, congrArg (· * Real.log x) root_sq,
    mul_lt_mul_of_pos_left Real.log_two_gt_d9 hr]

private theorem growth {n m k : ℕ} (hk : 2^22 ≤ k) (hm : n+k ≤ m)
    (h : 4 * (∏ i ∈ Icc 1 k, (n+i)) = ∏ i ∈ Icc 1 k, (m+i)) :
    (5 + root3)/2 * Real.log k < Real.log (n+1 : ℝ) + 5 * Real.log 2 := by
  have hp : 0 < k := by omega
  have hpr : (0:ℝ) < k := by positivity
  have hr : 0 ≤ root3*k := mul_nonneg (by linarith only [root_bounds.1]) hpr.le
  have hr' : 0 ≤ 2*(root3-1) := by linarith only [root_bounds.1]
  have hw : root3 * k < 2 * (k:ℝ) :=
    mul_lt_mul_of_pos_right (by linarith only [root_bounds.2]) hpr
  obtain ⟨hd,hs⟩ := separation hk hm h
  rw [product_eq, product_eq] at h
  let N := n+m+2*k
  have main := weighted hm (le_refl N) (by unfold N; omega) h
  have left := block_mass n k
  have right := (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity : 0 < (n+1 : ℝ))
    (show (n+1:ℝ) ≤ m+1 by exact_mod_cast (show n+1 ≤ m+1 by omega)))
    (by positivity : 0 ≤ 4 * (k:ℝ)^3 / 3)).trans (block_mass m k)
  have diff := (cap_mass hp (by omega : k ≤ m-n) hr hw).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have total := (cap_mass hp (by omega : k ≤ n+m+k+1) hpr.le (by linarith only [hpr])).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  have lower := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (saving_total hk (by unfold N; omega : k ≤ N)) hr')
      (sq_nonneg (k:ℝ))
  apply combine (by exact_mod_cast (show 4194304 ≤ k by omega))
  linarith only [main, left, right, diff, total, lower]

end Projection

private lemma four_log {k n m : ℕ} (hk : 2^22 ≤ k) (hm : m ≥ n+k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i))) :
    (5 + Real.sqrt 3)/2 * Real.log k < Real.log (n+1 : ℝ) + 5 * Real.log 2 := by
  have hp : 0 < ∏ i ∈ Icc 1 k, (n+i) := by
    apply prod_pos
    intro i hi
    obtain ⟨_,_⟩ := mem_Icc.mp hi
    omega
  rw [eq_div_iff (by exact_mod_cast hp.ne')] at h
  exact Projection.growth hk hm (by exact_mod_cast h)

/-- A lower bound of exponent (5 + √3)/2 for the first entry. -/
theorem four_projection {k n m : ℕ} (hk : 2^22 ≤ k) (hm : m ≥ n+k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i))) :
    (k:ℝ) ^ ((5 + Real.sqrt 3)/2) < 32 * (n+1 : ℝ) := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow hp, Real.log_mul (by norm_num) (by positivity),
    show (32:ℝ) = 2^5 by norm_num, Real.log_pow, add_comm _ (Real.log (n+1 : ℝ))]
  norm_num
  exact four_log hk hm h

private lemma scaled {k n m j b : ℕ} (hk : 2^22 ≤ k) (hm : m ≥ n+k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i)))
    (hj : 2^j ≤ k) (hb : 0 < b) (he : (32*b)^41 < 2^(15*j)) : b*k^3 < n+1 := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hu : (32*(b:ℝ))^41 < (2:ℝ)^(15*j) := by exact_mod_cast he
  have hv := Real.log_lt_log (by positivity) hu
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity),
    show (32:ℝ) = 2^5 by norm_num, Real.log_pow] at hv
  have hl := Real.log_le_log (by positivity) (show (2:ℝ)^j ≤ k by exact_mod_cast hj)
  rw [Real.log_pow] at hl
  have hw : (b:ℝ)*k^3 < n+1 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast at hv ⊢
    have ht : 1.7320508 ≤ Real.sqrt 3 := Projection.root_bounds.1
    linarith only [four_log hk hm h, hv, hl, Real.log_nonneg hp',
      mul_le_mul_of_nonneg_right ht (Real.log_nonneg hp')]
  exact_mod_cast hw

/-- The coefficient used to round the lower bound down to a multiple of k³. -/
def screenFactor (k : ℕ) :=
  if 2^27 ≤ k then 29 else if 2^26 ≤ k then 22 else if 2^25 ≤ k then 17 else
  if 2^24 ≤ k then 13 else if 2^23 ≤ k then 10 else if 2^22 ≤ k then 8 else 0

theorem four_start {k n m : ℕ} (hm : m ≥ n+k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i))) :
    screenFactor k * k^3 < n+1 := by
  unfold screenFactor
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
  · exact scaled (by omega) hm h h₁ (by decide) (by decide +kernel)
  · exact scaled (by omega) hm h h₂ (by decide) (by decide +kernel)
  · exact scaled (by omega) hm h h₃ (by decide) (by decide +kernel)
  · exact scaled (by omega) hm h h₄ (by decide) (by decide +kernel)
  · exact scaled (by omega) hm h h₅ (by decide) (by decide +kernel)
  · exact scaled (by omega) hm h h₆ (by decide) (by decide +kernel)
  · simp

theorem four_length86 {k n m : ℕ} (hn : n < 2^86) (hm : m ≥ n+k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i))) :
    k ≤ 138694916 := by
  by_contra! he
  have hk : 2^27 ≤ k := by omega
  have e := four_start hm h
  rw [screenFactor, if_pos hk] at e
  have := Nat.pow_le_pow_left (by omega : 138694917 ≤ k) 3
  omega

/-- Bounds on twice the center for the search from 2^72 up to 2^86. -/
theorem four_window {k n m : ℕ} (hl : 2^72 ≤ n) (hn : n < 2^86) (hm : m ≥ n+k)
    (h : (4 : ℚ) = (∏ i ∈ Icc 1 k, (m+i)) / (∏ i ∈ Icc 1 k, (n+i))) :
    max (2^73) (2 * (screenFactor k * k^3)) ≤ 2*n+k+1 ∧ 2*n+k+1 < 2^87+2^28 := by
  have := four_start hm h
  have := four_length86 hn hm h
  omega

end Erdos686
