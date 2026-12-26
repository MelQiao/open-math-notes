import BalanceLog

/-! # The nonzero gap between the true product and the linear prediction -/

namespace DecimalFixedPoint.Balance

variable {u v x y w L z g d : ℝ} {l : List ℝ}

theorem end_size (hl : size l ≤ d) (hd : d ≤ 1/100) (hw : |w| ≤ d)
    (he : scale (l++[y]) = 1+w) : size (l++[y]) ≤ 5*d := by
  have ha := near (hl.trans (show d ≤ 1/10 by linarith))
  have hb : 3/4 ≤ scale l := by linarith [(abs_le.mp ha).1]
  rw [scale_append,scale_cons,show scale [] = 1 by rfl,mul_one] at he
  have hy : |scale l*y| ≤ 3*d := by
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp ha
    obtain ⟨h₃,h₄⟩ := abs_le.mp hw
    constructor <;> linarith
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ scale l)] at hy
  rw [size_append,size_cons,show size [] = 0 by rfl]
  linarith [mul_le_mul_of_nonneg_right hb (abs_nonneg y)]

theorem bound_w (hL : 21 ≤ L) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v*(1+y)) (hv' : v*(1+y) ≤ 1) (hg : 1 ≤ g) (hg' : g ≤ 3)
    (hz : 0 < z) (hz' : z ≤ 1/10) (he : L*w = u*x+(1+v*(1+y))*z+g*z^2) :
    L*|w| ≤ |x|+3*z := by
  have hh : |u*x| ≤ |x| := by
    rw [abs_mul,abs_of_nonneg hu]
    exact mul_le_of_le_one_left (abs_nonneg _) hu'
  have h₁ : 0 ≤ (1+v*(1+y))*z := by positivity
  have h₂ : (1+v*(1+y))*z ≤ 2*z :=
    mul_le_mul_of_nonneg_right (by linarith) hz.le
  have h₃ : 0 ≤ g*z^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h₄ : g*z^2 ≤ z := by nlinarith [mul_le_mul_of_nonneg_right hg' (sq_nonneg z)]
  rw [← abs_of_nonneg (by linarith : 0 ≤ L),← abs_mul,he,abs_le]
  obtain ⟨h₅,h₆⟩ := abs_le.mp hh
  constructor <;> linarith

theorem small_w (hL : 21 ≤ L) (hx : |x| ≤ d) (hz : z ≤ d)
    (hw : L*|w| ≤ |x|+3*z) : |w| ≤ d := by
  linarith [mul_le_mul_of_nonneg_right hL (abs_nonneg w),abs_nonneg w]

private theorem quadratic_cost (hL : 21 ≤ L)
    (hw : L*|w| ≤ |x|+3*z) :
    L*(3/2*w^2) ≤ 5/7*(x^2+z^2) := by
  have h₁ : (L*|w|)^2 ≤ (|x|+3*z)^2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (abs_nonneg _)) hw _
  have h₂ : (|x|+3*z)^2 ≤ 10*(x^2+z^2) := by
    nlinarith only [sq_abs x,sq_nonneg (3*|x|-z)]
  have h₃ := h₁.trans h₂
  rw [mul_pow,sq_abs] at h₃
  have h₄ : 21*(L*w^2) ≤ L^2*w^2 := by
    rw [← mul_assoc,sq L]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (by linarith)) (sq_nonneg _)
  linarith only [h₃,h₄]

private theorem middle_term (hy : |y| ≤ 1/10) (hv : 0 ≤ v*(1+y))
    (hv' : v*(1+y) ≤ 1) (hz : 0 < z) : |v*y*z| ≤ 4*y^2+z^2/4 := by
  have hl : 1/2 < 1+y := by linarith [(abs_le.mp hy).1]
  have hv₀ : 0 ≤ v := nonneg_of_mul_nonneg_left hv (by linarith)
  have hv₂ : v ≤ 2 := by nlinarith
  rw [abs_mul,abs_mul,abs_of_nonneg hv₀,abs_of_pos hz]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv₂
    (abs_nonneg y)) hz.le
  nlinarith only [h₁,sq_nonneg (2*|y|-z/2),sq_abs y]

theorem gap (hL : 21 ≤ L) (hz : 0 < z) (hd : d ≤ 1/100) (hz' : z ≤ d)
    (hs : size (x::y::l) ≤ 5*d) (hp : scale (x::y::l) = 1+w)
    (hw : L*|w| ≤ |x|+3*z) (hw' : |w| ≤ d)
    (hv : 0 ≤ v*(1+y)) (hv' : v*(1+y) ≤ 1) (hg : 1 ≤ g) (hg' : g ≤ 3)
    (he : L*w = u*x+(1+v*(1+y))*z+g*z^2) :
    let Δ := L*(x::y::l).sum-u*x-(1+v)*z
    0 < Δ ∧ Δ ≤ 100*L*d^2 := by
  have hh : size (x::y::l) ≤ 1/10 := by linarith
  have ha := middle_term (head_size (tail_size hh)) hv hv' hz
  have hb := first_two hh
  have hc := (total_error hh).2
  rw [hp] at hb hc
  obtain ⟨hf,hi⟩ := log_bounds (hw'.trans (show d ≤ 1/10 by linarith))
  have hLp : 0 ≤ L := by linarith
  dsimp only
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left hb hLp
    have h₂ := (mul_le_mul_of_nonneg_left hi hLp).trans (quadratic_cost hL hw)
    have h₃ := mul_le_mul_of_nonneg_right hL (add_nonneg (sq_nonneg x) (sq_nonneg y))
    linarith only [he,h₁,h₂,h₃,(abs_le.mp ha).1,sq_nonneg x,sq_nonneg y,
      pow_pos hz 2,mul_le_mul_of_nonneg_right hg (sq_nonneg z)]
  · have h₁ : (x::y::l).sum-Real.log (1+w) ≤ 40*d^2 := by
      nlinarith only [hc,pow_le_pow_left₀ (size_nonneg _) hs 2,sq_nonneg d]
    have h₂ : |y| ≤ 5*d := head_size (tail_size hs)
    have h₃ := pow_le_pow_left₀ (abs_nonneg y) h₂ 2
    rw [sq_abs] at h₃
    linarith only [he,mul_le_mul_of_nonneg_left (show (x::y::l).sum-w ≤ 40*d^2
        by linarith only [h₁,hf]) hLp,
      (abs_le.mp ha).2,h₃,pow_le_pow_left₀ hz.le hz' 2,
      mul_le_mul_of_nonneg_right hg' (sq_nonneg z),
      mul_le_mul_of_nonneg_right hL (sq_nonneg d),sq_nonneg d]

end DecimalFixedPoint.Balance
