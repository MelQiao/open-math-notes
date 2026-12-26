import MixExact

/-! # Periods supported on two and five -/

namespace DecimalFixedPoint.Span.Tenth

open Rays

set_option exponentiation.threshold 2048

variable {m j f : ℕ}

private theorem cap (hm : 0 < m) (hw : m < 2^1112)
    (hj : m ∣ 10^j) : m ∣ 10^1112 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases hz : e = 0
  · simp [hz]
  have ht := hp.dvd_of_dvd_pow ((dvd_pow_self p hz).trans (hd.trans hj))
  have he := ((Nat.pow_le_pow_left hp.two_le e).trans (Nat.le_of_dvd hm hd)).trans_lt hw
  exact (pow_dvd_pow_of_dvd ht e).trans (pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right
    (by decide : 1 < (2:ℕ))).mp he).le)

private theorem apply_safe {L : ℕ} (hs : safe (second.term 1) second.step L)
    (ha : f ∣ second.term 1) (hk : cycle second f ∣ L) : f = 1 :=
  hs f ha ((cycles.mp hk).of_dvd (dvd_mul_left _ _))

theorem near (x : ℕ) (h : hits second f (1+10^j*x))
    (hk : cycle second f ∣ 10^j) : f = 1 := by
  have ha := ((divisors second_integral (by decide)).back (dvd_mul_of_dvd_left hk x) h).2
  obtain ⟨k,hk₀,hkf,hk₁⟩ := repeat_le second_integral (by decide) ha
    (Nat.pos_of_dvd_of_pos ha early.1)
  have hd := cycles.mpr (extract ((Nat.dvd_div_iff_mul_dvd (second_integral _)).mp ha)
    ((Nat.dvd_div_iff_mul_dvd (second_integral _)).mp hk₁))
  have hm := Nat.pos_of_dvd_of_pos hd hk₀
  have hl := (Nat.le_of_dvd hk₀ hd).trans_lt
    (hkf.trans_lt ((Nat.le_of_dvd early.1 ha).trans_lt early.2))
  exact apply_safe near_clear ha (cap hm hl hk)

end DecimalFixedPoint.Span.Tenth
