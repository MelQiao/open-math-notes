import StrideAbsorb

/-! # All sufficiently short orders supported on primes up to 8192 -/

namespace DecimalFixedPoint.Span

open Rays

set_option exponentiation.threshold 7500

private theorem exponent_test {p e i j : ℕ} (h : p^e < 2^2434)
    (hi : 0 < i) (hb : 2^j ≤ p^i) : j*e < 2434*i := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [pow_mul, pow_mul 2 2434 i]
  have hh := Nat.pow_le_pow_left hb e
  rw [← pow_mul p, mul_comm i e, pow_mul p] at hh
  exact hh.trans_lt (Nat.pow_lt_pow_left h hi.ne')

private theorem enough_copies {p e : ℕ} (hp : p.Prime) (h : p^e < 2^2434)
    (hu : p ≤ 8192) : e*p ≤ 1572864 := by
  by_cases h1 : p ≤ 512
  · have he := exponent_test (j:=1) h (by decide : 0 < 1) (by simpa using hp.two_le)
    have := Nat.mul_le_mul_left e h1
    omega
  by_cases h2 : p ≤ 4096
  · have he := exponent_test (j:=9) h (by decide : 0 < 1) (by rw [pow_one];omega)
    have := Nat.mul_le_mul_left e h2
    omega
  by_cases h3 : p ≤ 7500
  · have he := exponent_test (j:=12) h (by decide : 0 < 1) (by rw [pow_one];omega)
    have := Nat.mul_le_mul_left e h3
    omega
  have he := exponent_test (j:=38) h (by decide : 0 < 3)
    ((by decide : 2^38 ≤ (7500:ℕ)^3).trans (Nat.pow_le_pow_left (by omega) _))
  have := Nat.mul_le_mul_left e hu
  omega

private theorem copies_mass {p e K : ℕ} (hp : p.Prime) (h : e*p ≤ K+K/2) :
    p^e ∣ mass K :=
  dvd_mul_of_dvd_left ((powers p e hp.pos).trans (Nat.factorial_dvd_factorial h)) _

theorem smooth_mass {m : ℕ} (hm : 0 < m) (hl : m < 2^2434)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 8192) : m ∣ mass (2^20) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ m).mpr
  intro p e hp he
  rcases Nat.eq_zero_or_pos e with rfl|h
  · simp
  have hh := enough_copies hp ((Nat.le_of_dvd hm he).trans_lt hl)
    (hs p hp ((dvd_pow_self p h.ne').trans he))
  exact copies_mass (K:=2^20) hp hh

theorem smooth_clean {s : Series} {t w : ℕ}
    (hint : ∀ j, s.b ∣ s.num j) (hd : 0 < s.d)
    (ht : 0 < s.term t ∧ s.term t < 2^2434)
    (hs : safe (s.term t) s.step (mass (2^20)))
    (hw : ∀ p : ℕ, p.Prime → p ∣ w → p ≤ 8192) : Clean s t w := by
  intro k hk
  apply Nat.coprime_of_dvd
  intro p hp hf hg
  have hc := (divisors hint hd).positive (f:=p) (t:=t) ⟨hp.one_lt,hf⟩
  have hl := cycles.mpr (extract ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hf)
    ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hg))
  obtain ⟨j,hj,hjp,hfj⟩ := repeat_le hint hd hf hp.pos
  have hm := cycles.mpr (extract ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hf)
    ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hfj))
  have he := smooth_mass hc ((Nat.le_of_dvd hj hm).trans_lt
    (hjp.trans_lt ((Nat.le_of_dvd ht.1 hf).trans_lt ht.2)))
    (fun q hq h => hw q hq (h.trans (hl.trans hk)))
  exact hp.one_lt.ne' (hs p hf ((cycles.mp he).of_dvd (dvd_mul_left _ _)))

end DecimalFixedPoint.Span
