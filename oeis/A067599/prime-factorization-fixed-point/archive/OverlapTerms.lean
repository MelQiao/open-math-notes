import OverlapBlocks
import OrderTerms
import BalanceCode

/-! # Uniform product and least common multiple estimate for every admissible prefix -/

namespace DecimalFixedPoint.Overlap

open OeisA67599 Progression

variable {m d s : ℕ}

noncomputable def quot (m d i : ℕ) := term m (d+period m*i)

private theorem quot_dvd (hd : fits m d) (i : ℕ) :
    quot m d i ∣ a m*10^(d+1+period m*i)+1 := by
  have hi : fits m (d+period m*i) := by
    apply (fits_iff hd).mpr
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact dvd_mul_right ..
  unfold quot term
  apply dvd_of_mul_left_eq (m-10)
  rw [Nat.mul_div_cancel' hi]
  ring

/-- Any set S of indices inside an interval of length (2^r)^2. -/
theorem product_lcm (hm : 2 ≤ m) (hd : fits m d) (hs : period m ≤ 3*s^2)
    (r u : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, u ≤ i ∧ i < u+(2^r)^2) :
    S.prod (quot m d) ≤ (10*a m)^(192*(s*2^r)^3) * S.lcm (quot m d) :=
  within (quot_dvd hd) (PowerOrder.code_ne hm) (by have := Balance.code_lower hm;omega)
    (period_bounds hd).1 hs r u S hS

#print axioms product_lcm

end DecimalFixedPoint.Overlap
