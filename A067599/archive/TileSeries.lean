import TileOnes

/-! # Common factors of repunits and of geometric sums with ratio 100 -/

namespace DecimalFixedPoint.Tiles

variable {f b d p : ℕ}

theorem strong_series (hf : 0 < f) (i j : ℕ) :
    Nat.gcd (series f i) (series f j) = series f (Nat.gcd i j) := by
  have ht := Nat.one_lt_pow hf.ne' (by decide : 1<10)
  have he (s : ℕ) : (10^f-1)*series f s=(10^f)^s-1 := by
    rw [← pow_mul,← series_eq f s,Nat.add_sub_cancel]
  apply Nat.eq_of_mul_eq_mul_left (show 0<10^f-1 by omega)
  rw [← Nat.gcd_mul_left,he,he,he,Nat.pow_sub_one_gcd_pow_sub_one]

theorem subseries (hf : 0<f) (hd : d ∣ b) : series f d ∣ series f b := by
  have hg := strong_series hf d b
  rw [Nat.gcd_eq_left hd] at hg
  exact hg ▸ Nat.gcd_dvd_right (series f d) (series f b)

theorem odd_part (h : Nat.Coprime b 2) : series 1 b ∣ series 2 b := by
  have hc : Nat.Coprime (series 1 b) (series 1 2) := by
    rw [Nat.coprime_iff_gcd_eq_one,strong_series (by decide),h.gcd_eq_one]
    rfl
  apply hc.dvd_of_dvd_mul_left
  rw [← combine]
  exact series_dvd (dvd_mul_left _ _)

def smallProduct : ℕ := 3*7*13*17*19*31*41*61*71

private theorem multiple : smallProduct ∣ series 2 2520 := by
  apply (Nat.mul_dvd_mul_iff_left (show 0<10^2-1 by decide)).mp
  have he := series_eq 2 2520
  rw [show (10^2-1)*series 2 2520=10^(2*2520)-1 from Nat.eq_sub_of_add_eq he]
  decide +kernel

theorem sieve (hb : Nat.Coprime b 30) : Nat.Coprime (series 2 b) smallProduct := by
  have hg : Nat.gcd b 2520 ∣ 7 := by
    have h := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left b 2520) (hb.pow_right 3)
    exact h.dvd_of_dvd_mul_left ((Nat.gcd_dvd_right b 2520).trans (by decide : 2520 ∣ 30^3*7))
  have h : Nat.gcd (series 2 b) smallProduct ∣ series 2 7 := by
    have hd := Nat.dvd_gcd (Nat.gcd_dvd_left (series 2 b) smallProduct)
      ((Nat.gcd_dvd_right _ _).trans multiple)
    rw [strong_series (by decide)] at hd
    exact hd.trans (subseries (by decide) hg)
  exact Nat.Coprime.eq_one_of_dvd
    (Nat.Coprime.of_dvd_left h (by decide +kernel : Nat.Coprime (series 2 7) smallProduct))
    (Nat.gcd_dvd_right _ _)

end DecimalFixedPoint.Tiles
