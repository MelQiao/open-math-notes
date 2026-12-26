import EvenCheck
import EvenPrefix

/-! # Every fixed point of OEIS A067599 has a prime of multiplicity one. -/

namespace DecimalFixedPoint

open OeisA67599

/-- There is no powerful fixed point, with no restriction on decimal length. -/
theorem singleton {n : ℕ} (hn : 2 ≤ n) (ha : a n = n) :
    ∃ p ∈ n.primeFactors, n.factorization p = 1 := by
  by_contra! h
  have hr (p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ n.factorization p := by
    have hne := h p hp
    have hpos := exponent_pos hn hp
    omega
  exact Even.even_impossible hn ha hr (powerful_ends_two hn ha hr).1 Even.checked

/-- Equivalent divisibility formulation. -/
theorem prime_once {n : ℕ} (hn : 2 ≤ n) (ha : a n = n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬p^2 ∣ n := by
  obtain ⟨p,hp,he⟩ := singleton hn ha
  have h := Nat.prime_of_mem_primeFactors hp
  refine ⟨p,h,Nat.dvd_of_mem_primeFactors hp,?_⟩
  intro hd
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization h (by omega : n ≠ 0)).mp hd
  omega

end DecimalFixedPoint
