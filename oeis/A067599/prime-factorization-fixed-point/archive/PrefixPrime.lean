import CyclePrime
import Mathlib.Tactic.NormNum.Prime

/-! # The square-free part of the prefix discriminant -/

namespace DecimalFixedPoint.Period
open ShortCycle

def C : ℕ := 47248315331081

theorem disc : 4782969*3143^2 = C+4000 := by decide

private def cert : List Link := [
  ⟨4496311,3,[2,3,3,3,3,5,7,13,61]⟩,
  ⟨206830307,2,[2,23,4496311]⟩,
  ⟨C,3,[2,2,2,5,5711,206830307]⟩]

set_option maxRecDepth 4000 in
theorem C_prime : Nat.Prime C := by
  have good : valid cert [2,3,5,7,13,23,61,5711] = true := by decide +kernel
  refine valid_primes ?_ good C (by simp [cert])
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

#print axioms C_prime

end DecimalFixedPoint.Period
