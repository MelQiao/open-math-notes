import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # An elementary two-sided estimate on the error in the linear approximation -/

namespace DecimalFixedPoint.Balance

noncomputable section

open Real

variable {x y w d : ℝ} {l : List ℝ}

def size (l : List ℝ) : ℝ := (l.map (fun t => |t|)).sum

def scale (l : List ℝ) : ℝ := (l.map (fun t => 1+t)).prod

@[simp] theorem size_cons (x : ℝ) (l : List ℝ) : size (x::l) = |x|+size l := rfl

@[simp] theorem scale_cons (x : ℝ) (l : List ℝ) : scale (x::l) = (1+x)*scale l := rfl

theorem size_append (l r : List ℝ) : size (l++r) = size l+size r := by
  simp only [size, List.map_append, List.sum_append]

theorem scale_append (l r : List ℝ) : scale (l++r) = scale l*scale r := by
  simp only [scale, List.map_append, List.prod_append]

theorem size_nonneg (l : List ℝ) : 0 ≤ size l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact add_nonneg (abs_nonneg _) ih

theorem head_size (h : size (x::l) ≤ d) : |x| ≤ d :=
  (le_add_of_nonneg_right (size_nonneg _)).trans h

theorem tail_size (h : size (x::l) ≤ d) : size l ≤ d :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans h

theorem near (h : size l ≤ 1/10) : |scale l-1| ≤ 2*size l := by
  induction l with
  | nil => norm_num [size, scale]
  | cons x l ih =>
    specialize ih (tail_size h)
    have hu : |scale l| ≤ 2 := by
      rw [abs_le] at ih ⊢
      constructor <;> linarith [tail_size h]
    rw [scale_cons,size_cons,show (1+x)*scale l-1=x*scale l+(scale l-1) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,mul_add,mul_comm 2 |x|]
    exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) ih

private theorem inv_error (h : |x| ≤ 1/10) :
    x-log (1+x) ≤ 3/2*x^2 := by
  have hx : 0 < 1+x := by linarith [(abs_le.mp h).1]
  have ha : (1+x)⁻¹ ≤ 3/2 := by
    rw [← one_div,div_le_iff₀ hx]
    linarith [(abs_le.mp h).1]
  have h₀ : (1+x)*(1+x)⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  have h₁ : x-(1-(1+x)⁻¹) = x^2*(1+x)⁻¹ := by
    linear_combination (1-x)*h₀
  linarith only [h₁,one_sub_inv_le_log_of_pos hx,
    mul_le_mul_of_nonneg_left ha (sq_nonneg x)]

private theorem log_error (h : |x| ≤ 1/10) :
    x^2/5 ≤ x-log (1+x) := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  have hx : 0 < 1+x := by linarith
  have hv : 0 < 1+x/2 := by linarith
  have ht := log_le_sub_one_of_pos (div_pos hx (pow_pos hv 2))
  rw [log_div hx.ne' (pow_pos hv 2).ne',log_pow] at ht
  norm_num at ht
  have hn : (1+x)/(1+x/2)^2 ≤ 1-x^2/5 := by
    rw [div_le_iff₀ (pow_pos hv 2)]
    have h₀ : 4*(1+x/2)^2 ≤ 5 := by
      nlinarith [mul_nonneg (show 0 ≤ x+1/10 by linarith) (sub_nonneg.mpr hr)]
    nlinarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg x)]
  linarith only [ht,hn,log_le_sub_one_of_pos hv]

private theorem split_log (h : size (x::l) ≤ 1/10) :
    log (scale (x::l)) = log (1+x)+log (scale l) := by
  have h₀ := (abs_le.mp (near (tail_size h))).1
  exact log_mul (by linarith [(abs_le.mp (head_size h)).1] : 1+x ≠ 0)
    (by linarith [tail_size h] : scale l ≠ 0)

theorem total_error (h : size l ≤ 1/10) :
    0 ≤ l.sum-log (scale l) ∧ l.sum-log (scale l) ≤ 3/2*(size l)^2 := by
  induction l with
  | nil => norm_num [size, scale]
  | cons x l ih =>
    obtain ⟨ha,hb⟩ := ih (tail_size h)
    rw [split_log h,List.sum_cons,size_cons]
    constructor
    · linarith [log_error (head_size h),sq_nonneg x]
    · nlinarith only [hb,inv_error (head_size h),sq_abs x,
        mul_nonneg (abs_nonneg x) (size_nonneg l)]

theorem first_two (h : size (x::y::l) ≤ 1/10) :
    (x^2+y^2)/5 ≤ (x::y::l).sum-log (scale (x::y::l)) := by
  rw [split_log h,split_log (tail_size h),List.sum_cons,List.sum_cons]
  linarith only [log_error (head_size h),log_error (head_size (tail_size h)),
    (total_error (tail_size (tail_size h))).1]

theorem log_bounds (h : |w| ≤ 1/10) : 0 ≤ w-log (1+w) ∧ w-log (1+w) ≤ 3/2*w^2 :=
  ⟨by linarith [log_error h,sq_nonneg w],inv_error h⟩

end

end DecimalFixedPoint.Balance
