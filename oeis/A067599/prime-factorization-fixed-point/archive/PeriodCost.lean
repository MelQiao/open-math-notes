import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short averages for sums of periodic functions

The error is charged to each summand at its own period, including when two
periods share prime factors. A common period is used only for the mean.
-/

namespace DecimalFixedPoint.Sieve

open Finset

private theorem shift (f : ℕ → ℝ) (a T : ℕ) :
    (∑ t ∈ range T, f (a+t)) + ∑ t ∈ range a, f t =
    (∑ t ∈ range T, f t) + ∑ t ∈ range a, f (T+t) := by
  rw [add_comm, ← sum_range_add, Nat.add_comm a T, sum_range_add]

private theorem rotate {k M : ℕ} {f : ℕ → ℝ}
    (hk : k ∣ M) (hf : ∀ i j : ℕ, i ≡ j [MOD k] → f i = f j) (a : ℕ) :
    ∑ t ∈ range M, f (a+t) = ∑ t ∈ range M, f t := by
  have h (i : ℕ) : f (M+i) = f i := by
    exact hf _ _ (by simpa using (Nat.modEq_zero_iff_dvd.mpr hk).add_right i)
  have he := shift f a M
  simp only [h] at he
  exact add_right_cancel he

private theorem compare {k : ℕ} {f : ℕ → ℝ} {H : ℝ} (hk : 0 < k)
    (hf : ∀ i j : ℕ, i ≡ j [MOD k] → f i = f j) (hb : ∀ i, |f i| ≤ H)
    (s a T : ℕ) :
    ∑ t ∈ range T, f (s+t) ≤ (∑ t ∈ range T, f (a+t)) + 2*k*H := by
  let v := fun n => f (a+n)
  let j := (s + (k - a % k)) % k
  have hj : a+j ≡ s [MOD k] := by
    have h : j ≡ s + (k - a % k) [MOD k] := Nat.mod_mod _ _
    apply (h.add_left a).trans
    have h' : a ≡ a % k [MOD k] := (Nat.mod_mod _ _).symm
    apply (h'.add_right _).trans
    rw [show a%k+(s+(k-a%k)) = k+s by have := Nat.mod_lt a hk; omega]
    simp
  have eq (i : ℕ) : f (s+i) = v (j+i) := by
    unfold v
    rw [← add_assoc]
    exact hf _ _ (hj.symm.add_right i)
  have h₁ : ∑ t ∈ range j, v (T+t) ≤ (j:ℝ)*H := by
    simpa using sum_le_sum (s := range j) (fun i _ =>
      (le_abs_self (v (T+i))).trans (hb _))
  have h₂ : ∑ t ∈ range j, -H ≤ ∑ t ∈ range j, v t :=
    sum_le_sum (fun i _ => (abs_le.mp (hb (a+i))).1)
  simp only [sum_const,card_range,nsmul_eq_mul] at h₂
  have hk' : (j:ℝ)*H ≤ k*H := by
    apply mul_le_mul_of_nonneg_right _ ((abs_nonneg _).trans (hb 0))
    exact_mod_cast (Nat.mod_lt (s+(k-a%k)) hk).le
  simp only [eq]
  change _ ≤ (∑ t ∈ range T, v t) + _
  linarith only [shift v j T, h₁, h₂, hk']

theorem period_cost {M : ℕ} {f : ℕ → ℝ} {k : ℕ} {H : ℝ}
    (hM : 0 < M) (hk : k ∣ M)
    (hf : ∀ i j : ℕ, i ≡ j [MOD k] → f i = f j) (hb : ∀ i, |f i| ≤ H)
    (s T : ℕ) :
    (M:ℝ)*(∑ t ∈ range T, f (s+t)) ≤
      (T:ℝ)*(∑ t ∈ range M, f t) + (M:ℝ)*(2*k*H) := by
  have hc := sum_le_sum (s := range M) (fun a _ =>
    compare (Nat.pos_of_dvd_of_pos hk hM) hf hb s a T)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm] at hc
  have h (i : ℕ) : ∑ t ∈ range M, f (t+i) = ∑ t ∈ range M, f t := by
    simpa only [Nat.add_comm i] using rotate hk hf i
  simpa only [h,sum_const,card_range,nsmul_eq_mul] using hc

end DecimalFixedPoint.Sieve
