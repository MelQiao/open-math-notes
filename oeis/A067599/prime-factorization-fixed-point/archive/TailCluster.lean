import TailBinary
import GapLift
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

/-! # At most three lowest-slope factors in the binary normalization -/

namespace DecimalFixedPoint.Gap
noncomputable section
open Polynomial

variable {D t : ℕ}

def binaryTail (D : ℕ) (b : ZMod 4) : (ZMod 4)[X] :=
  1 + (X+1)^D + C (2*b) * (X+1)^(D+1)

private theorem tail_coeff (b : ZMod 4) (j : ℕ) :
    (binaryTail D b).coeff j =
    (if j = 0 then 1 else 0) + ↑(D.choose j) + 2*b*↑((D+1).choose j) := by
  rw [binaryTail,coeff_add,coeff_add,coeff_one,coeff_C_mul,
    coeff_X_add_one_pow,coeff_X_add_one_pow]

theorem twice_zero (n : ℕ) : 2 * (n : ZMod 4) = 0 ↔ 2 ∣ n := by
  rw [← Nat.cast_ofNat (R := ZMod 4) (n := 2),← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff,show 4 = 2*2 by rfl]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide),Nat.mul_dvd_mul_left 2⟩

private theorem twice_tail (b : ZMod 4) (j : ℕ) (hj : 0 < j) :
    2 * (binaryTail D b).coeff j = 0 ↔ 2 ∣ D.choose j := by
  rw [tail_coeff,if_neg hj.ne',zero_add,mul_add,
    show ∀ x y : ZMod 4, 2 * (2*x*y) = 0 by decide,add_zero,twice_zero]

private theorem shifted (P Q : (ZMod 4)[X]) (b : ZMod 4)
    (he : binaryTail D b = P*Q)
    (hp : C 2 * P = C 2 * X^t)
    (hl : X^(t-1) ∣ P-C 2) :
    (∀ j, 0 < j → j < t → 2 ∣ D.choose j) ∧
    (∀ i, i+1 < t → 2 ∣ D.choose (i+t) → (binaryTail D b).coeff i = 0) := by
  have hmul : C 2 * binaryTail D b = X^t * (C 2 * Q) := by
    rw [he,← mul_assoc,hp]
    ring
  have hint : X^(t-1) ∣ binaryTail D b - C 2 * Q := by
    rw [he,← sub_mul]
    exact dvd_mul_of_dvd_left hl _
  constructor
  · intro j hj hjt
    rw [← twice_tail b j hj,← coeff_C_mul,hmul,coeff_X_pow_mul',if_neg hjt.not_ge]
  · intro i hi ht
    have hz := (twice_tail (D := D) b (i+t) (by omega)).mpr ht
    rw [← coeff_C_mul,hmul,coeff_X_pow_mul] at hz
    have hv := X_pow_dvd_iff.mp hint i (by omega)
    rwa [coeff_sub,hz,sub_zero] at hv

/-- Here the variable has been translated by 1. The first condition on
P is its reduction modulo two, the second records the constant correction
to a product of linear factors which all vanish at the translated origin. -/
theorem binary_cluster (P Q : (ZMod 4)[X]) (b : ZMod 4) (hd : 0 < D)
    (he : binaryTail D b = P*Q)
    (hp : C 2 * P = C 2 * X^t)
    (hl : X^(t-1) ∣ P-C 2) : t ≤ 3 := by
  by_cases ht : t ≤ 3
  · exact ht
  obtain ⟨h,hs⟩ := shifted P Q b he hp hl
  have h4 : 4 ∣ D := force_power (e := 1) (k := 1) (p := 2)
    (by decide) hd (fun j hj he' => by simpa using h j hj (by norm_num at he'; omega))
  have hz := (ZMod.natCast_eq_zero_iff D 4).mpr h4
  apply low_cluster hd h
  · by_cases hu : 2 ∣ D.choose t
    · refine ⟨1+t,by omega,by omega,fun hv => ?_⟩
      have hzero := hs 0 (by omega) (by simpa using hu)
      have hone := hs 1 (by omega) hv
      simp only [tail_coeff,if_pos,if_false,Nat.choose_zero_right,Nat.cast_one,
        Nat.choose_one_right,Nat.cast_add,hz,zero_add,mul_one,one_ne_zero] at hzero hone
      exact (show ∀ x : ZMod 4, 1+1+2*x = 0 → 2*x = 0 → False by decide) b hzero hone
    · exact ⟨t,le_rfl,Nat.le_succ _,hu⟩
  · intro j hj hjt hj'
    obtain _ | k := j
    · omega
    have h1 := twice_zero (D.choose k) |>.mpr (h k (by omega) (by omega))
    have h2 := twice_zero (D.choose (k+1)) |>.mpr (h (k+1) (by omega) (by omega))
    have hh := hs (k+1) hjt hj'
    rw [tail_coeff,if_neg (by omega),zero_add,Nat.choose_succ_succ',Nat.cast_add,
      (show ∀ x y z : ZMod 4, 2*x = 0 → 2*y = 0 → 2*z*(x+y) = 0 by decide)
        _ _ b h1 h2,add_zero] at hh
    exact (ZMod.natCast_eq_zero_iff _ _).mp hh

#print axioms binary_cluster

end
end DecimalFixedPoint.Gap
