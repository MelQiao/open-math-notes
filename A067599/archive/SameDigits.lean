import SameLength

/-! # Lifting the common phase to an admissible decimal length -/

namespace DecimalFixedPoint.Progression

open OeisA67599

theorem phase_fits {m r d h b : ℕ} (hr : fits m r) (hh : period m = 2*h)
    (he : (r+1)%2 = (d+1)%2) (hj : b = (d+1)/2)
    (hc : b ≡ (r+1)/2 [MOD h]) : fits m d := by
  subst b
  rw [fits_iff hr, hh]
  apply Nat.ModEq.symm
  apply Nat.ModEq.add_right_cancel' 1
  have hw := (hc.mul_left' 2).add_right ((d+1)%2)
  rwa [show 2*((d+1)/2)+(d+1)%2 = d+1 by omega,
    show 2*((r+1)/2)+(d+1)%2 = r+1 by omega] at hw

theorem phase_sieve {m d b R y : ℕ} (hf : fits m d)
    (hj : (d+1)/2 ≡ b [MOD R])
    (hh : ∀ p : ℕ, p.Prime → p ≤ y → ¬p ∣ 10 → p-1 ∣ R)
    (hs : ∀ p : ℕ, p.Prime → p ≤ y → ¬p ∣ 10 → ¬ p ∣ paired (a m) b) :
    ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ term m d := by
  intro p hp hy ht
  have hn : ¬p ∣ 10 := by
    intro h
    have h1 := ((coprime_word hf).of_dvd_left (dvd_mul_of_dvd_left h _)).of_dvd_right ht
    exact (Nat.coprime_primes hp hp).mp h1 rfl
  have : Fact p.Prime := ⟨hp⟩
  have h10 : (10 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 10 p).mp hn
  have h100 : (100 : ZMod p) ≠ 0 := by
    rw [show (100 : ZMod p) = 10^2 by norm_num]
    exact pow_ne_zero 2 h10
  have h1 := ZMod.pow_card_sub_one_eq_one h100
  have hfin : IsOfFinOrder (100 : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1, by have := hp.one_lt; omega, h1⟩
  have he := hfin.pow_eq_pow_iff_modEq.mpr
    (hj.of_dvd ((orderOf_dvd_iff_pow_eq_one.mpr h1).trans (hh p hp hy hn)))
  have hq := ht.trans (paired_dvd hf)
  apply hs p hp hy hn
  simp only [paired, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat, he] at hq ⊢
  exact hq

theorem same_digits {m r d h b R y : ℕ}
    (hr : fits m r) (hper : period m = 2*h)
    (he : (r+1)%2 = (d+1)%2) (hc : (d+1)/2 ≡ (r+1)/2 [MOD h])
    (hj : (d+1)/2 ≡ b [MOD R])
    (hh : ∀ p : ℕ, p.Prime → p ≤ y → ¬p ∣ 10 → p-1 ∣ R)
    (hs : ∀ p : ℕ, p.Prime → p ≤ y → ¬p ∣ 10 → ¬ p ∣ paired (a m) b)
    (hlo : 10*a m+10 < m) (hhi : m ≤ 100*a m+10) (hd : m ≤ d) :
    fits m d ∧ (Nat.digits 10 (term m d)).length = d ∧ m < term m d ∧
      (∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ term m d) ∧
      ((term m d).Prime → a (m * term m d) = m * term m d) := by
  have hf := phase_fits hr hper he rfl hc
  have hw := digits hf (by omega) hlo hhi
  have hq : m < term m d := by
    have h' := Nat.lt_pow_self (n := d-2) (show 1 < 10 by decide)
    have h'' := (Nat.lt_digits_length_iff (b := 10) (k := d-1) (by decide) (term m d)).mp
      (by rw [hw]; omega)
    rw [show d-1 = d-2+1 by omega, pow_succ] at h''
    omega
  refine ⟨hf, hw, hq, phase_sieve hf hj hh hs, ?_⟩
  intro hp
  apply (last_prime_iff (by omega : 2 ≤ m) hp (fun _ hi =>
    lt_of_le_of_lt (Nat.le_of_mem_primeFactors hi) hq)).mpr
  rw [shift, hw]
  exact Nat.mul_div_cancel' hf

end DecimalFixedPoint.Progression
