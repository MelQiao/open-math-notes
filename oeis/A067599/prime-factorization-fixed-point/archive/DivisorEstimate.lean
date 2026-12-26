import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# An explicit elementary divisor estimate

For a prime p ≥ 2^k the inequality (e+1)^k ≤ p^e costs nothing.
For each smaller prime we lose at most k^k, by dividing e into
blocks of size k. The result works at every scale.
-/

namespace DecimalFixedPoint.Sparse

variable {n e p k Y X : ℕ}

private theorem local_bound (hp : p.Prime) (hk : 0 < k) (e : ℕ) :
    (e+1)^k ≤ (if p < 2^k then k^k else 1) * p^e := by
  split
  · have ht : e+1 ≤ k*2^(e/k) := by
      have h : e/k < 2^(e/k) := Nat.lt_two_pow_self
      exact (Nat.div_lt_iff_lt_mul hk).mp h |>.trans_le (by rw [mul_comm])
    calc
      _ ≤ (k*2^(e/k))^k := Nat.pow_le_pow_left ht _
      _ = k^k*(2:ℕ)^(k*(e/k)) := by rw [mul_pow,← pow_mul,mul_comm (e/k)]
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
        (Nat.mul_div_le e k)).trans (Nat.pow_le_pow_left hp.two_le _))
  · rename_i h
    rw [one_mul]
    calc
      _ ≤ ((2:ℕ)^e)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = ((2:ℕ)^k)^e := by rw [← pow_mul,← pow_mul,mul_comm e]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_not_gt h) _

theorem divisors_le (hk : 0 < k) (hn : n ≤ X^2) (hX : X ≤ Y^k) :
    n.divisors.card ≤ k^(2^k)*Y^2 := by
  rcases eq_or_ne n 0 with rfl | hn'
  · simp
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  have hcount : (n.primeFactors.filter (fun p => p < 2^k)).card ≤ 2^k := by
    conv_rhs => rw [← Finset.card_range (2^k)]
    exact Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  rw [Nat.card_divisors hn',← Finset.prod_pow,mul_pow]
  apply (Finset.prod_le_prod' (s := n.primeFactors) (fun p hp =>
    local_bound (Nat.prime_of_mem_primeFactors hp) hk (n.factorization p))).trans
  rw [Finset.prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn',
    ← Finset.prod_filter (fun p => p < 2^k) (fun _ => k^k),Finset.prod_const]
  apply Nat.mul_le_mul
  · rw [← pow_mul,← pow_mul,mul_comm (2^k)]
    exact Nat.pow_le_pow_right hk (Nat.mul_le_mul_left _ hcount)
  · rw [← pow_mul,mul_comm 2,pow_mul]
    exact hn.trans (Nat.pow_le_pow_left hX _)

end DecimalFixedPoint.Sparse
