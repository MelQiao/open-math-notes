import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer restrictions from the radii of roots in a fixed template

If two different lengths have the same differences of the quotients in
the divisibility test at the roots, those differences are proportional to
the differences of the logarithmic radii. This forces a strictly concave
quadratic dependence of the output exponents on these radii.
-/

namespace DecimalFixedPoint.TemplateGaps

variable {s t l r y z : ℤ}

/-- Here s,t are displacements from the largest radius, l,r are the
corresponding differences of the integer quotients, and y,z are changes
in the exponents of the normalized polynomial values. -/
theorem chord {B B' X X' : ℤ} (hx : X ≠ X')
    (h₁ : y = B*s - l*(X+s)) (h₂ : z = B*t - r*(X+t))
    (h₃ : y = B'*s - l*(X'+s)) (h₄ : z = B'*t - r*(X'+t)) :
    t*l = s*r ∧ t*y = s*z + t*s*(r-l) := by
  have hp : (t*l-s*r)*(X-X') = 0 := by
    linear_combination t*h₁ - s*h₂ - t*h₃ + s*h₄
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hx))
  refine ⟨he, ?_⟩
  linear_combination t*h₁ - s*h₂ - X*he

theorem strictly_above (hs : 0 < s) (ht : s < t)
    (h : t*y = s*z + t*s*(r-l)) (hz : 0 < z) :
    s*(r-l) < y := by
  have h₂ : t * (s*(r-l)) < t*y := by
    rw [h, ← mul_assoc]
    exact lt_add_of_pos_left _ (mul_pos hs hz)
  exact lt_of_mul_lt_mul_left h₂ (hs.trans ht).le

theorem no_flat_end (hs : 0 < s) (ht : s < t) (hl : l < r)
    (h : t*y = s*y + t*s*(r-l)) : 0 < y := by
  have he : (t-s)*y = t*s*(r-l) := by rw [sub_mul]; omega
  have hp : 0 < (t-s)*y := he ▸ mul_pos (mul_pos (hs.trans ht) hs) (sub_pos.mpr hl)
  exact pos_of_mul_pos_right hp (sub_nonneg.mpr ht.le)

/-- Equal exponents at two different radii and equal signs. The difference
of the two quotient indices is then positive and even. -/
theorem same_value (hs : 0 < s) (ht : s < t) (hl : l < r)
    (hr : t*l = s*r) (h : t*y = s*y + t*s*(r-l))
    (he : (r-l)%2 = 0) : y = s*r ∧ s*(l+2) ≤ y := by
  have hzero : (t-s)*(y-s*r) = 0 := by linear_combination h - s*hr
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_pos.mpr ht).ne')
  exact ⟨hh, hh.symm ▸ mul_le_mul_of_nonneg_left (by omega : l+2 ≤ r) hs.le⟩

theorem next_to_last {d : ℤ} (hd : 3 ≤ d) (hs : d-2 ≤ s)
    (ht : s < t) (hl : d-2 ≤ l) (hr : l < r) (hp : t*l = s*r)
    (h : t*y = s*y + t*s*(r-l)) (he : (r-l)%2 = 0) :
    (d-2)*d ≤ y := by
  apply le_trans _ (same_value (by omega) ht hr hp h he).2
  exact mul_le_mul hs (by omega) (by omega) (by omega)

theorem last_four (hs : 2 ≤ s) (ht : s < t) (hl : 2 ≤ l)
    (hr : l < r) (hp : t*l = s*r)
    (h : t*y = s*y + t*s*(r-l)) (he : (r-l)%2 = 0) :
    8 ≤ y :=
  next_to_last (d := 4) (by decide) hs ht hl hr hp h he

/-- Discrete part of the width classification after the height estimates.
h is the last drop, P is the number of forced zeros in the prefix. -/
theorem last_pattern {d a w C h P L : ℤ}
    (hd : 3 ≤ d) (hd' : d ≤ 5) (ha : 1 ≤ a) (hw : w < a)
    (hh : 1 ≤ h) (hh' : h ≤ 2) (hc : C-w ≤ h*(d-1))
    (hp : 0 ≤ P) (hp' : P ≤ 1)
    (hb : w+d-2+min (a-w) h ≤ P)
    (hu : P+1 ≤ C) (hl : L ≤ C+2) (h₅ : d = 5 → w+9 ≤ L)
    (hs : 2*(d-1)-1 ≤ C-w → C = a ∧ P+2 ≤ C ∧ (d = 5 → w+9 ≤ C)) :
    d = 4 ∧ h = 2 ∧ C = a ∧ C-w = 6 ∧
      ((a = 2 ∧ w = -4 ∧ P = 0) ∨ (a = 3 ∧ w = -3 ∧ P = 1)) := by
  rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl <;> omega

end DecimalFixedPoint.TemplateGaps

