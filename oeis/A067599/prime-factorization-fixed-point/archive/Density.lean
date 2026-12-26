import Count
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Density zero for the fixed points of A067599

This is a bound on the number of solutions, not a resolution of existence.
-/

namespace DecimalFixedPoint

open Filter Topology Asymptotics

private theorem decade {X : ℕ} (hX : 0 < X) :
    let D := Nat.log 100 X + 1
    (fixedCount X : ℝ) ≤ 250000 * 10^D * (D : ℝ)^4 ∧
    ((10:ℝ)^D)^2 ≤ 100 * X := by
  let D := Nat.log 100 X + 1
  have hx₁ : 100^(Nat.log 100 X) ≤ X := Nat.pow_log_le_self _ hX.ne'
  have hx₂ : X ≤ 10^(2*D) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 100) X).le
  have hh : 0 < D := Nat.succ_pos _
  have hc : fixedCount X ≤ 250000 * 10^D * D^4 := by
    apply (fixedCount_le hx₂).trans
    calc
      _ ≤ 600*10^D*(2*D)^2*2*(3*D)*(17*D) := by
        apply Nat.mul_le_mul _ (by omega)
        apply Nat.mul_le_mul _ (by omega)
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 244800 * 10^D * D^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hd : (10^D)^2 ≤ 100 * X := by
    rw [← pow_mul, mul_comm D, pow_mul, show D = Nat.log 100 X + 1 from rfl, pow_succ']
    exact Nat.mul_le_mul_left 100 hx₁
  constructor
  · exact_mod_cast hc
  · exact_mod_cast hd

/-- The proportion of solutions tends to zero, even with no restrictions. -/
theorem density_zero :
    Tendsto (fun X : ℕ => (fixedCount X : ℝ) / X) atTop (𝓝 0) := by
  let d := fun X : ℕ => Nat.log 100 X + 1
  have ht : Tendsto d atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (100^m)] with X hX
    exact (Nat.le_log_of_pow_le (by decide : 1 < 100) hX).trans (Nat.le_succ _)
  have hu : Tendsto (fun X : ℕ => 25000000 * ((d X : ℝ)^4 / 10^d X)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (((tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<10)).comp ht).const_mul
        25000000)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun X => by positivity
  filter_upwards [eventually_ge_atTop 1] with X hX
  obtain ⟨hc,hd⟩ := decade hX
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by exact_mod_cast (show 0 < X from hX)) (by positivity)).mpr
  calc
    _ ≤ 250000 * 10^d X * (d X : ℝ)^4 * 10^d X := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 250000 * (d X : ℝ)^4 * (10^d X)^2 := by ring
    _ ≤ 250000 * (d X : ℝ)^4 * (100*X) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

/-- A square-root upper bound up to the fourth power of a logarithm. -/
theorem fixedCount_isBigO :
    (fun X : ℕ => (fixedCount X : ℝ)) =O[atTop]
      (fun X : ℕ => Real.sqrt X * (Real.log X)^4) := by
  have hl : 0 < Real.log 100 := Real.log_pos (by norm_num)
  refine isBigO_iff.mpr ⟨2500000 * (2/Real.log 100)^4,?_⟩
  filter_upwards [eventually_ge_atTop 100] with X hX
  let D := Nat.log 100 X + 1
  have hx : 0 < X := by omega
  have h₁ : (100:ℝ)^(Nat.log 100 X) ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 100 hx.ne'
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow] at h₂
  have h₃ : Real.log 100 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hd : (D:ℝ) ≤ (2/Real.log 100)*Real.log X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    unfold D
    push_cast
    linarith
  obtain ⟨hc,hs⟩ := decade hx
  have hs' : (10:ℝ)^D ≤ 10 * Real.sqrt X := by
    calc
      _ ≤ Real.sqrt ((10 * Real.sqrt X)^2) := by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        exact hs.trans_eq (by ring)
      _ = _ := Real.sqrt_sq (by positivity)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 250000 * 10^D * (D:ℝ)^4 := hc
    _ ≤ 250000 * (10 * Real.sqrt X) * ((2/Real.log 100)*Real.log X)^4 := by
      gcongr
    _ = _ := by ring

end DecimalFixedPoint
