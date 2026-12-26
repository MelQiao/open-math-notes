import Progression
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Families from primitive roots

For a prime denominator with 10 of full order every target is attained.
A divisor of ten times the word is coprime to every integer quotient.
The analytic construction of the denominators is separate.
-/

namespace DecimalFixedPoint.Progression

open OeisA67599

theorem primitive_start {m : ℕ} (hp : (m-10).Prime)
    (ho : period m = m-10-1) (hlo : 10*a m+10 < m) (hhi : m ≤ 100*a m+10) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ m-10-1 ∧ fits m r := by
  let P := m-10
  have : Fact (Nat.Prime P) := ⟨hp⟩
  have hP : 1 < P := hp.one_lt
  have : NeZero (P-1) := ⟨by omega⟩
  have hroot : IsPrimitiveRoot (10 : ZMod P) (P-1) := by
    change IsPrimitiveRoot (10 : ZMod (m-10)) (m-10-1)
    rw [← ho]
    exact IsPrimitiveRoot.orderOf _
  let c : ZMod P := ((10*a m : ℕ) : ZMod P)
  have hc : c ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by omega : 0 < 10*a m) ((ZMod.natCast_eq_zero_iff _ P).mp h)
    omega
  obtain ⟨i, _, hi⟩ := hroot.eq_pow_of_pow_eq_one
    (ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr (inv_ne_zero hc)))
  have hf : fits m (i+(P-1)) := by
    change P ∣ _
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    change c * (10 : ZMod P) ^ (i + (P-1)) + 1 = 0
    rw [pow_add, hroot.pow_eq_one, mul_one, hi, mul_neg, mul_inv_cancel₀ hc, neg_add_cancel]
  obtain ⟨r, _, hr, hr', h, _⟩ := first hf (by omega)
  exact ⟨r, hr, ho ▸ hr', h⟩

theorem coprime_word {m d : ℕ} (hf : fits m d) :
    (10*a m).Coprime (term m d) := by
  have he : (m-10)*term m d = 10*a m*10^d+1 := Nat.mul_div_cancel' hf
  have h : (10*a m*10^d).Coprime (10*a m*10^d+1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  rw [← he] at h
  exact (h.of_dvd_left (dvd_mul_right _ _)).of_dvd_right (dvd_mul_left _ _)

/-- Every positive shift from the first length is already larger than the prefix.
Only primality of the quotient is still needed to produce a fixed point. -/
theorem primitive_family {m : ℕ} (hp : (m-10).Prime)
    (ho : period m = m-10-1) (hlo : 10*a m+10 < m) (hhi : m ≤ 100*a m+10) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ m-10-1 ∧
      (∀ d, fits m d ↔ r ≡ d [MOD m-10-1]) ∧
      ∀ t : ℕ, 1 ≤ t →
        let d := r + (m-10-1)*t
        let q := term m d
        (Nat.digits 10 q).length = d ∧ m < q ∧
        (10*a m).Coprime q ∧ (q.Prime → a (m*q) = m*q) := by
  obtain ⟨r, hr, hr', hf⟩ := primitive_start hp ho hlo hhi
  have eqv : ∀ d, fits m d ↔ r ≡ d [MOD m-10-1] := by
    intro d
    rw [fits_iff hf, ho]
  refine ⟨r, hr, hr', eqv, ?_⟩
  intro t ht
  let d := r + (m-10-1)*t
  have hd : fits m d := by
    apply (eqv d).mpr
    rw [Nat.modEq_iff_dvd' (show r ≤ d by unfold d; omega)]
    exact Nat.add_sub_cancel_left r ((m-10-1)*t) ▸ dvd_mul_right (m-10-1) t
  have ht' := Nat.mul_le_mul_left (m-10-1) ht
  have hm : 2 ≤ m := by omega
  have hd' : m-10 ≤ d := by unfold d; omega
  have hw := digits hd (by omega) hlo hhi
  have hq : m < term m d := by
    have h' := Nat.lt_pow_self (n := d-2) (show 1 < 10 by decide)
    have h'' := (Nat.lt_digits_length_iff (b := 10) (k := d-1) (by decide) (term m d)).mp
      (by rw [hw]; omega)
    rw [show d-1 = d-2+1 by omega, pow_succ] at h''
    omega
  refine ⟨hw, hq, coprime_word hd, ?_⟩
  intro hprime
  apply (last_prime_iff hm hprime (fun _ hi => lt_of_le_of_lt
    (Nat.le_of_mem_primeFactors hi) hq)).mpr
  change (m-10)*term m d = 10*a m * shift (term m d) + 1
  rw [shift, hw]
  exact Nat.mul_div_cancel' hd

end DecimalFixedPoint.Progression
