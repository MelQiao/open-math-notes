import Weight
import Mathlib.Data.Nat.Prime.Factorial

/-! # The finite product for a bound on the square of the decimal encoding -/

namespace DecimalFixedPoint.CodeNorm

def small : Finset ℕ := Finset.range 2155

def test (p : ℕ) : Bool :=
  1 < p && p < 2155 && Nat.gcd p (Nat.factorial (min 47 (p-1))) == 1

def cost (p : ℕ) := if test p then p^3 else 1
def gain (p : ℕ) := if test p then max ((10*shift p)^2) (p^3) else 1

theorem accepted {p : ℕ} (h : p.Prime) (hp : p<2155) : test p := by
  have hg := h.coprime_factorial_of_lt (show min 47 (p-1)<p by have := h.pos; omega)
  simp only [test, hg.gcd_eq_one, h.one_lt, hp, decide_true, Bool.and_true, beq_self_eq_true]

theorem test_bound {p : ℕ} (h : test p) : 1<p ∧ p<2155 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

private def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => accum f k * f k

private theorem fold (f : ℕ → ℕ) (k : ℕ) : (∏ p ∈ Finset.range k,f p)=accum f k := by
  induction k with
  | zero => simp [accum]
  | succ k ih => rw [Finset.prod_range_succ,ih,accum]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem allowance : (∏ p ∈ small, gain p) ≤ 10^154 * ∏ p ∈ small, cost p := by
  rw [small,fold,fold]
  decide +kernel

end DecimalFixedPoint.CodeNorm
