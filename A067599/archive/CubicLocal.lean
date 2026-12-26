import CubicShift

/-! # The three nonconstant decimal coefficients cannot all agree -/

namespace DecimalFixedPoint.Cubic

/-- The coefficient equations after rescaling the argument to be 1 at the candidate.
Here x already includes the contribution of the entire prefix. -/
structure Match (m x y z a b c u v w : ℚ) : Prop where
  first : lin m a b c u v w = (10*b+1)*z+10*w
  second : quad m a b c u v w = (10*a+1)*y*z+10*v*z
  third : top m u v w = (x+10*u)*y*z

variable {p : ℕ} [Fact p.Prime] {m x y z a b c u v w r : ℚ}

theorem shrink (hx : padicNorm p x < 1) (hy : padicNorm p y ≤ r) (h : 0 < r) :
    padicNorm p (x*y) < r := by
  rw [padicNorm.mul]
  exact (mul_le_mul_of_nonneg_left hy (padicNorm.nonneg _)).trans_lt
    (by simpa using mul_lt_mul_of_pos_right hx h)

theorem shrink' (hy : padicNorm p y < 1) (hx : padicNorm p x ≤ r) (h : 0 < r) :
    padicNorm p (x*y) < r := by
  rw [mul_comm]
  exact shrink hy hx h

private theorem push (ht : padicNorm p 10 < 1)
    (ha : padicNorm p (a+u) = 1) (hu : padicNorm p u ≤ r) (hr : 1 ≤ r) :
    padicNorm p (10*a+1) ≤ r := by
  have hb : padicNorm p a ≤ r := by
    simpa using norm_diff_le (ha.le.trans hr) hu
  exact padicNorm.nonarchimedean.trans (max_le
      (shrink ht hb (zero_lt_one.trans_le hr)).le (padicNorm.one.le.trans hr))

theorem small_radius (hs : p = 2 ∨ p = 5) (ht : padicNorm p 10 < 1)
    (hm : padicNorm p m = 1) (ha : padicNorm p (a+u) = 1)
    (hb : padicNorm p (b+v) = 1) (hc : padicNorm p (c+w) = 1)
    (hx : padicNorm p x ≤ 1) (hy : padicNorm p y < 1) (hz : padicNorm p z < 1)
    (he : Match m x y z a b c u v w) : radius p u v w < 1 := by
  let r := radius p u v w
  by_contra! hj
  have hr : 1 ≤ r := hj
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨hu,hvw⟩ := max_le_iff.mp (le_refl r)
  obtain ⟨hv,hw⟩ := max_le_iff.mp hvw
  apply at_shift hs hm ha hb hc hr rfl
  · rw [he.first]
    exact norm_sum_lt (shrink' hz (push ht hb hv hr) hr') (shrink ht hw hr')
  · rw [he.second]
    exact norm_sum_lt (shrink' hz (shrink' hy (push ht ha hu hr) hr').le hr')
      (shrink' hz (shrink ht hv hr').le hr')
  · rw [he.third]
    have h₀ := padicNorm.nonarchimedean.trans (max_le (hx.trans hr) (shrink ht hu hr').le)
    exact shrink' hz (shrink' hy h₀ hr').le hr'

theorem big_square (hm : padicNorm p m = 1) (ht : padicNorm p 10 < 1)
    (hz : 0 < padicNorm p z) (hzy : padicNorm p z ≤ padicNorm p y)
    (hyx : padicNorm p y < padicNorm p x) (hr : radius p u v w = r)
    (he : top m u v w = (x+10*u)*y*z) :
    padicNorm p y * padicNorm p z < r*r := by
  obtain ⟨hu,hvw⟩ := max_le_iff.mp hr.le
  obtain ⟨hv,hw⟩ := max_le_iff.mp hvw
  have h := (padicNorm.nonneg _).trans hu
  have hy := hz.trans_le hzy
  by_contra! hq
  have hle := (mul_self_le_mul_self_iff h hy.le).mpr
    (hq.trans (mul_le_mul_of_nonneg_left hzy hy.le))
  have hs := (shrink ht (hu.trans hle) hy).trans hyx
  have hmax := (padicNorm.add_eq_max_of_ne hs.ne').trans (max_eq_left hs.le)
  have hupp := mul_le_mul
    (mul_le_mul hu hv (padicNorm.nonneg _) h) hw (padicNorm.nonneg _) (mul_nonneg h h)
  have hd := congrArg (padicNorm p) he
  simp only [top,padicNorm.mul,hm,one_mul,hmax] at hd
  apply (hupp.trans (mul_le_mul_of_nonneg_right hq h)).not_gt
  rw [hd,mul_assoc (padicNorm p x),mul_comm (_ * _) r]
  exact mul_lt_mul_of_pos_right (hle.trans_lt hyx) (mul_pos hy hz)

theorem impossible (hs : p = 2 ∨ p = 5) (ht : padicNorm p 10 < 1)
    (hm : padicNorm p m = 1) (ha : padicNorm p (a+u) = 1)
    (hb : padicNorm p (b+v) = 1) (hc : padicNorm p (c+w) = 1)
    (hx : padicNorm p x ≤ 1) (hz : 0 < padicNorm p z)
    (hzy : padicNorm p z ≤ padicNorm p y) (hyx : padicNorm p y < padicNorm p x)
    (he : Match m x y z a b c u v w) : False := by
  let r := radius p u v w
  have hr : r < 1 := small_radius hs ht hm ha hb hc hx
    (hyx.trans_le hx) (hzy.trans_lt (hyx.trans_le hx)) he
  obtain ⟨hu,hvw⟩ := max_le_iff.mp (le_refl r)
  obtain ⟨hv,hw⟩ := max_le_iff.mp hvw
  have h := (padicNorm.nonneg _).trans hu
  have hq : padicNorm p y * padicNorm p z < r*r := big_square hm ht hz hzy hyx rfl he.third
  have hj : padicNorm p z < r := by
    by_contra! hle
    exact hq.not_ge (mul_le_mul (hle.trans hzy) hle h (padicNorm.nonneg _))
  have hr' := hz.trans hj
  apply at_units hs hm (unit_of_shift ha (hu.trans_lt hr))
    (unit_of_shift hb (hv.trans_lt hr)) (unit_of_shift hc (hw.trans_lt hr)) hr' rfl
  · rw [he.first]
    apply norm_sum_lt _ (shrink ht hw hr')
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left hz.le
      (push ht hb (hv.trans hr.le) le_rfl)).trans_lt hj
  · rw [he.second]
    apply norm_sum_lt
    · rw [mul_assoc,padicNorm.mul,padicNorm.mul]
      exact (mul_le_of_le_one_left (mul_nonneg (padicNorm.nonneg _) hz.le)
        (push ht ha (hu.trans hr.le) le_rfl)).trans_lt hq
    · rw [padicNorm.mul]
      exact (mul_le_mul_of_nonneg_right (shrink ht hv hr').le hz.le).trans_lt
        (mul_lt_mul_of_pos_left hj hr')

end DecimalFixedPoint.Cubic
