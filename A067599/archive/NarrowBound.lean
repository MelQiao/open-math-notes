import NarrowWalk
import Reduction

/-! # An interval certificate for any number of digits up to sixteen -/

namespace DecimalFixedPoint.Narrow

open OeisA67599 Tail DecimalFixedPoint.Uniform

theorem interval_bound {n D : ℕ} (hD : D ≤ 16) (hc : (all (10^D)).accept = true)
    (hn : 2 ≤ n) (ha : a n = n) : 10^D ≤ n := by
  by_contra! h
  obtain ⟨ho,hf,hb,hv,hw⟩ := Counting.factor_data hn ha h
  generalize n.primeFactorsList.dedup = l at ho hf hb hv hw
  have hst : State n (10^D) 1 0 (10^D) l :=
    ⟨Nat.pow_le_pow_right (by decide) hD,by decide,ho,
      fun r hr => ⟨Nat.prime_of_mem_primeFactors (hf r hr),exponent_pos hn (hf r hr)⟩,
      by rw [one_mul,hv];exact h,hw,le_rfl,by rw [one_mul,hv];exact hb.symm⟩
  match l with
  | [] =>
    change 1 = n at hv
    omega
  | [p] =>
    have hp := hst.head
    simp only [value,List.map_singleton,List.prod_singleton] at hv
    rcases hp.2.eq_or_lt with he | he
    · rw [← he,pow_one] at hv
      exact fixed_not_prime ha (hv ▸ hp.1)
    · exact no_perfect_power hp.1.two_le he (by rwa [hv])
  | _::_::_ => exact all_sound hst (aligned hw) hc

end DecimalFixedPoint.Narrow
