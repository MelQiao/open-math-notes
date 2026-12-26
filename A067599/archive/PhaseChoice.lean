import PhaseNegative
import PhaseUnion

/-! # Admissible choices of the primes on the first side of the partition -/

namespace DecimalFixedPoint.Span

open Rays

set_option exponentiation.threshold 2600
set_option maxHeartbeats 1500000

variable {P : ℕ}

theorem split37 (hs : safe (first.term 0) 930 (mass (2^20)))
    (hp : 0 < P) (hd : 233233 ∣ P) (hl : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 419) :
    splitClean first P := by
  apply split_of_phases (a:=5) (t:=0) hp (by decide : 0 < 7)
    ((by decide : 7 ∣ 233233).trans hd)
  · exact fun _ x => small_phase first_integral (by decide) (by decide +kernel) hl hs x
  exact fun k t hk hn => far37 (hk.of_dvd_right hd) hn

theorem split74 (hs : safe (second.term 3) 199 (mass (2^20)))
    (hp : 0 < P) (hd : 2 ∣ P) (hl : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 419) :
    splitClean second P := by
  apply split_of_phases (a:=1) (t:=3) hp (by decide : 0 < 1) (one_dvd _)
  · exact fun _ x => small_phase second_integral (by decide) (by decide +kernel) hl hs x
  intro k t hk hn
  rw [one_mul] at hn
  exact far74 (hk.of_dvd_right hd) hn

theorem bounds37 (p : ℕ) (hp : p.Prime) (hd : p ∣ 233233) : p ≤ 419 := by
  rw [show 233233 = 91*11*233 by decide,hp.dvd_mul,hp.dvd_mul] at hd
  rcases hd with (h|h)|h
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)

end DecimalFixedPoint.Span
