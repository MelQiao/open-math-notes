import SparseGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith

/-! # Subpolynomial and cube-root bounds for A067599 fixed points -/

namespace DecimalFixedPoint

open Filter Asymptotics

private theorem sparse_asymptotic {v : ℕ} (hv : v ≤ 1) {ε : ℝ} (he : 0 < ε) :
    (fun X : ℕ => (sparseCount X (2+v) : ℝ)) =O[atTop]
      (fun X : ℕ => (X:ℝ)^((v:ℝ)/3+ε)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hm' : 0 < m := by exact_mod_cast ((by positivity : (0:ℝ) < 1/ε).trans hm)
  have hn : 3*m ≠ 0 := by omega
  obtain ⟨C,hC⟩ := Sparse.uniform_power hm' hv
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hu : 0 ≤ (X:ℝ)^((v:ℝ)/3+ε) := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hu]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).mp
  have hb : ((sparseCount X (2+v) : ℝ))^(3*m) ≤ (C:ℝ) * (X:ℝ)^(m*v+1) := by
    exact_mod_cast hC X hX
  rw [mul_pow]
  refine hb.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact_mod_cast Nat.le_self_pow hn C
  · rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_natCast (X:ℝ) (m*v+1)]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    nlinarith [(div_lt_iff₀ he).mp hm]

theorem at_most_two {ε : ℝ} (he : 0 < ε) :
    (fun X : ℕ => (sparseCount X 2 : ℝ)) =O[atTop] (fun X : ℕ => (X:ℝ)^ε) := by
  simpa only [Nat.add_zero,Nat.cast_zero,zero_div,zero_add] using
    sparse_asymptotic (by decide : 0 ≤ (1:ℕ)) he

theorem at_most_three {ε : ℝ} (he : 0 < ε) :
    (fun X : ℕ => (sparseCount X 3 : ℝ)) =O[atTop] (fun X : ℕ => (X:ℝ)^(1/3+ε)) := by
  simpa only [Nat.cast_one] using sparse_asymptotic (v := 1) le_rfl he

end DecimalFixedPoint
