import CubicNorm

/-! # Comparing the first two coefficients at either of two centres -/

namespace DecimalFixedPoint.Cubic

variable {p : ℕ} [Fact p.Prime] {a b c u v w m r : ℚ}

def lin (m a b c u v w : ℚ) := m*(u*b*c+a*v*c+a*b*w)

def quad (m a b c u v w : ℚ) := m*(u*v*c+u*b*w+a*v*w)

def top (m u v w : ℚ) := m*u*v*w

def radius (p : ℕ) (u v w : ℚ) :=
  max (padicNorm p u) (max (padicNorm p v) (padicNorm p w))

omit [Fact p.Prime] in
theorem norm_unit_ne (ha : padicNorm p a = 1) : a ≠ 0 := by
  intro h
  rw [h,padicNorm.zero] at ha
  exact zero_ne_one ha

theorem at_units (hs : p = 2 ∨ p = 5)
    (hm : padicNorm p m = 1) (ha : padicNorm p a = 1)
    (hb : padicNorm p b = 1) (hc : padicNorm p c = 1)
    (h : 0 < r) (hr : radius p u v w = r)
    (h₁ : padicNorm p (lin m a b c u v w) < r)
    (h₂ : padicNorm p (quad m a b c u v w) < r*r) : False := by
  have ha' := norm_unit_ne ha
  have hb' := norm_unit_ne hb
  have hc' := norm_unit_ne hc
  apply slopes (a := u/a) (b := v/b) (c := w/c) hs h
  · simp only [padicNorm.div,ha,hb,hc,div_one]
    exact hr
  · rw [show lin m a b c u v w = m*a*b*c*(u/a+v/b+w/c) by
      unfold lin
      field_simp] at h₁
    simpa only [padicNorm.mul,hm,ha,hb,hc,one_mul] using h₁
  · rw [show quad m a b c u v w =
        m*a*b*c*(u/a*(v/b)+u/a*(w/c)+v/b*(w/c)) by
      unfold quad
      field_simp] at h₂
    simpa only [padicNorm.mul,hm,ha,hb,hc,one_mul] using h₂

theorem at_shift (hs : p = 2 ∨ p = 5)
    (hm : padicNorm p m = 1) (ha : padicNorm p (a+u) = 1)
    (hb : padicNorm p (b+v) = 1) (hc : padicNorm p (c+w) = 1)
    (h : 1 ≤ r) (hr : radius p u v w = r)
    (h₁ : padicNorm p (lin m a b c u v w) < r)
    (h₂ : padicNorm p (quad m a b c u v w) < r)
    (h₃ : padicNorm p (top m u v w) < r) : False := by
  have hk := norm_sum_lt (norm_sum_lt h₃ h₃) h₃
  apply at_units hs hm ha hb hc (zero_lt_one.trans_le h) hr
  · rw [show lin m (a+u) (b+v) (c+w) u v w =
        (lin m a b c u v w + (quad m a b c u v w + quad m a b c u v w)) +
        (top m u v w + top m u v w + top m u v w) by unfold lin quad top;ring]
    exact norm_sum_lt (norm_sum_lt h₁ (norm_sum_lt h₂ h₂)) hk
  · rw [show quad m (a+u) (b+v) (c+w) u v w =
        quad m a b c u v w + (top m u v w + top m u v w + top m u v w) by
          unfold quad top
          ring]
    exact (norm_sum_lt h₂ hk).trans_le (le_mul_of_one_le_right (zero_le_one.trans h) h)

theorem unit_of_shift (ha : padicNorm p (a+u) = 1)
    (hu : padicNorm p u < 1) : padicNorm p a = 1 := by
  have ht : padicNorm p (-u) < padicNorm p (a+u) := by
    rw [padicNorm.neg,ha]
    exact hu
  simpa only [max_eq_left hu.le,padicNorm.neg,add_neg_cancel_right,ha] using
    (padicNorm.add_eq_max_of_ne ht.ne')

end DecimalFixedPoint.Cubic
