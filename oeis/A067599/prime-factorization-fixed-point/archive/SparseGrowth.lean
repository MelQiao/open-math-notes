import SparseCount
import Mathlib.Data.Nat.Log

/-!
# Power estimates with a constant independent of the search range

Use blocks of 24m decimal digits. This absorbs the two width parameters
and the divisor bound in the exponent 1/(3m).
-/

namespace DecimalFixedPoint.Sparse

variable {X m v N : ℕ}

private def coef (m : ℕ) :=
  10^201 + 10^201*(24*m+1) + 10^156*(24*m+1)^2*(8*m)^(2^(8*m))

private theorem at_scale (hm : 0 < m) (hv : v ≤ 1) (hx : X ≤ 10^(24*m*N)) :
    sparseCount X (2+v) ≤ coef m * 10^((8*m*v+8)*N) := by
  let H := 10^(8*m*v*N)
  have hc : 2+v = 3 → X ≤ H^3 := by
    intro h
    unfold H
    rw [← pow_mul,show v = 1 by omega,show 8*m*1*N*3 = 24*m*N by ring]
    exact hx
  have hy : X ≤ (10^(3*N))^(8*m) := by
    rw [← pow_mul,show 3*N*(8*m) = 24*m*N by ring]
    exact hx
  have hb : 24*m*N+1 ≤ (24*m+1)*10^N := by
    have h : N+1 ≤ 10^N := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
    exact (show 24*m*N+1 ≤ (24*m+1)*(N+1) by nlinarith).trans (Nat.mul_le_mul_left _ h)
  apply (estimate (by omega) hc (by unfold H;positivity) hx (by omega) hy).trans
  unfold coef
  rw [add_mul,add_mul]
  refine Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) ?_) ?_
  · rw [mul_assoc (10^201) (24*m+1)]
    refine Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ ?_))
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
  · refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2))).trans_eq ?_
    unfold H
    rw [mul_pow (24*m+1),← pow_mul,← pow_mul,show (8*m*v+8)*N = 8*m*v*N+N*2+3*N*2 by ring,
      pow_add,pow_add]
    ring

/-- With v = 0 the exponent is 1/(3m). With v = 1 it is 1/3 + 1/(3m). -/
theorem uniform_power (hm : 0 < m) (hv : v ≤ 1) :
    ∃ C : ℕ, ∀ X : ℕ, 0 < X → (sparseCount X (2+v))^(3*m) ≤ C*X^(m*v+1) := by
  let B := 10^(24*m)
  have hb : 1 < B := one_lt_pow₀ (by decide) (by omega)
  refine ⟨(coef m)^(3*m)*B^(m*v+1),fun X hX => ?_⟩
  let N := Nat.log B X + 1
  have hx : X ≤ 10^(24*m*N) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self hb X).le
  have hn : B^N ≤ B*X := by
    rw [show N = Nat.log B X+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self B hX.ne')
  refine (Nat.pow_le_pow_left (at_scale hm hv hx) _).trans ?_
  rw [mul_pow,← pow_mul,show (8*m*v+8)*N*(3*m) = 24*m*N*(m*v+1) by ring,
    pow_mul 10 _ (m*v+1),pow_mul 10 (24*m) N,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mul_pow]
  exact Nat.pow_le_pow_left hn _

end DecimalFixedPoint.Sparse
