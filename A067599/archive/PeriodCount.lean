import PrefixSieve
import Mathlib.Data.Real.Basic

/-! # A simultaneous divisibility test has discrepancy at most one in every interval -/

namespace DecimalFixedPoint.Period
open Finset

theorem one_class {A M X t : ℕ} (hM : 0 < M) (hx : X.Coprime M)
    (hit : M ∣ A*X^t+1) : ∃ r : ℕ, 0 < r ∧ ∀ s : ℕ, M ∣ A*X^s+1 ↔ s ≡ t [MOD r] := by
  let x := (X:ZMod M)
  have fin : IsOfFinOrder x := by
    refine isOfFinOrder_iff_pow_eq_one.mpr
      ⟨M.totient,Nat.totient_pos.mpr hM,?_⟩
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hx)
    rw [Nat.cast_pow,Nat.cast_one] at this
    exact this
  have test (i : ℕ) : M ∣ A*X^i+1 ↔ (A:ZMod M)*x^i = -1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      Nat.cast_pow,eq_neg_iff_add_eq_zero]
  have ht := (test t).mp hit
  have hu : IsUnit (A:ZMod M) := isUnit_of_mul_isUnit_left
    (show IsUnit ((A:ZMod M)*x^t) by rw [ht]; exact isUnit_one.neg)
  refine ⟨orderOf x,fin.orderOf_pos,fun s => ?_⟩
  rw [test,← ht,← fin.pow_eq_pow_iff_modEq]
  exact ⟨fun h => hu.mul_left_cancel h,fun h => congrArg _ h⟩

private theorem rotate {r : ℕ} (hr : 0 < r) (t b : ℕ) :
    let k := r-1-t%r
    (b+k)%r+1 = (if b ≡ t [MOD r] then r else 0) + (b+1+k)%r := by
  intro k
  have ht := Nat.mod_lt t hr
  have h1 : (t+k)%r = r-1 := by
    rw [← Nat.mod_add_mod,show t%r+k=r-1 by unfold k; omega,Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.mod_lt (b+k) hr
  rw [show b+1+k=b+k+1 by omega,← Nat.mod_add_mod (b+k) r 1]
  split
  next h =>
    have h3 : (b+k)%r=r-1 := (show (b+k)%r = (t+k)%r from h.add_right k).trans h1
    rw [h3,Nat.sub_add_cancel hr,Nat.mod_self,add_zero]
  next h =>
    have h3 : (b+k)%r ≠ r-1 := fun e => h (Nat.ModEq.add_right_cancel' k (e.trans h1.symm))
    rw [Nat.mod_eq_of_lt (show (b+k)%r+1 < r by omega),zero_add]

theorem class_error {r : ℕ} (hr : 0 < r) (t b N : ℕ) :
    |(∑ i ∈ range N, if b+i ≡ t [MOD r] then (1:ℝ) else 0) - N*(1/(r:ℝ))| < 1 := by
  let k := r-1-t%r
  have hh (n : ℕ) :
      (r:ℝ)*(∑ i ∈ range n, if b+i ≡ t [MOD r] then (1:ℝ) else 0) +
        (( (b+n+k)%r : ℕ):ℝ) = n+(((b+k)%r:ℕ):ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,Nat.cast_succ]
      have h := congrArg (Nat.cast : ℕ → ℝ) (rotate hr t (b+n))
      change (((b+n+k)%r+1 : ℕ):ℝ) =
        (((if b+n ≡ t [MOD r] then r else 0)+(b+n+1+k)%r : ℕ):ℝ) at h
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,
        Nat.add_assoc b n 1] at h
      split <;> split at h <;> first | contradiction | linarith
  have h0 : (0:ℝ) < r := by exact_mod_cast hr
  have hh₁ : (((b+k)%r:ℕ):ℝ) < r := by exact_mod_cast Nat.mod_lt _ hr
  have hh₂ : (((b+N+k)%r:ℕ):ℝ) < r := by exact_mod_cast Nat.mod_lt _ hr
  have h1 : 0 ≤ (((b+k)%r:ℕ):ℝ) := by positivity
  have h2 : 0 ≤ (((b+N+k)%r:ℕ):ℝ) := by positivity
  have he (x : ℝ) : (r:ℝ)* |x| = |(r:ℝ)*x| := by rw [abs_mul,abs_of_pos h0]
  rw [← mul_lt_mul_iff_right₀ h0,he,mul_sub,
    show (r:ℝ)*((N:ℝ)*(1/(r:ℝ)))=N by
      rw [mul_left_comm,one_div,mul_inv_cancel₀ h0.ne',mul_one],
    mul_one,abs_lt]
  constructor <;> linarith [hh N]

#print axioms one_class
#print axioms class_error

end DecimalFixedPoint.Period
