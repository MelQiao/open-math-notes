import FourUpper

/-! # The last exponent in the four-prime case -/

namespace DecimalFixedPoint.Four
open OeisA67599

variable {p r s q u v z w : ℕ}

theorem Case.has_once (h : Case p r s q u v z w)
    (hs : ∃ t : ℕ, t.Prime ∧ t ∣ p^u*r^v*s^z*q^w ∧ ¬t^2 ∣ p^u*r^v*s^z*q^w) :
    HasOnce u v z w := by
  have hu := h.hu
  have hv := h.hv
  have hz := h.hz
  unfold HasOnce
  by_contra! hf
  obtain ⟨t,ht,hd,hn⟩ := hs
  rcases ht.dvd_mul.mp hd with hd | hd
  · rcases ht.dvd_mul.mp hd with hd | hd
    · rcases ht.dvd_mul.mp hd with hd | hd
      · rw [(Nat.prime_dvd_prime_iff_eq ht h.hp).mp (ht.dvd_of_dvd_pow hd)] at hn
        exact hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _) _) _)
      · rw [(Nat.prime_dvd_prime_iff_eq ht h.hr).mp (ht.dvd_of_dvd_pow hd)] at hn
        exact hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (pow_dvd_pow r (by omega)) _) _) _)
    · rw [(Nat.prime_dvd_prime_iff_eq ht h.hs).mp (ht.dvd_of_dvd_pow hd)] at hn
      exact hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow s (by omega)) _) _)
  · rw [(Nat.prime_dvd_prime_iff_eq ht h.hq).mp (ht.dvd_of_dvd_pow hd)] at hn
    exact hn (dvd_mul_of_dvd_right (pow_dvd_pow q h.hw) _)

theorem last_of_once (hc : squareJobs.accept = true) (hd : sideJobs.accept = true)
    (hh : highJobs.accept = true)
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (hq : q.Prime)
    (pr : p < r) (rs : r < s) (sq : s < q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (ha : a (p^u*r^v*s^z*q^w) = p^u*r^v*s^z*q^w)
    (hn : 10^15 ≤ p^u*r^v*s^z*q^w)
    (ho : ∃ t : ℕ, t.Prime ∧ t ∣ p^u*r^v*s^z*q^w ∧ ¬t^2 ∣ p^u*r^v*s^z*q^w) :
    w = 1 := by
  by_contra! hf
  have h : Case p r s q u v z w := ⟨hp,hr,hs,hq,pr,rs,sq,hu,hv,hz,by omega,
    ha.symm.trans (equation hp hr hs hq pr rs sq hu hv hz hw)⟩
  have ht := h.has_once ho
  by_cases hw2 : w=2
  · subst w
    exact exclude_two hc hd h ht
  exact exclude_high h hh hn ht (by omega)

end DecimalFixedPoint.Four
