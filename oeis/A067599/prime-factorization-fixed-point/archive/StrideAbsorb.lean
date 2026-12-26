import StrideOrbit

/-! # A sufficiently divisible dilation absorbs every short gap -/

namespace DecimalFixedPoint.Span

open Rays

variable {s : Series} {t f w i k d a H K : ℕ}

/-- Only the primes dividing the gap require any depth in the dilation. -/
theorem absorb_gap (hd : 0 < d) (hl : d < 2^a) (hk : d ∣ w*k)
    (hw : ∀ p : ℕ, p.Prime → p ∣ k → p^a ∣ w) : d ∣ w := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ d).mpr
  intro p e hp he
  by_cases h : p ∣ k
  · have hx := lt_of_le_of_lt ((Nat.pow_le_pow_left hp.two_le e).trans
      (Nat.le_of_dvd hd he)) hl
    have hle := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hx
    exact (Nat.pow_dvd_pow _ hle.le).trans (hw p hp h)
  · exact ((hp.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_right (he.trans hk)

theorem stride_cycle (hint : ∀ j, s.b ∣ s.num j) (hd : 0 < s.d)
    (hA : 1 < anchorBase s t) (hB : anchorBase s t ≤ 2^H)
    (hk : 0 < k) (hk' : k ≤ K)
    (hw : ∀ p : ℕ, p.Prime → p ∣ k → p^(H*(2*K)) ∣ w)
    (hx : hits s f (t+w*i)) (hy : hits s f (t+w*(i+k))) :
    cycle s f ∣ w ∧ f ∣ s.term t := by
  have hc := divisors hint hd
  obtain ⟨ha,hb⟩ := stride_cycle_bound hint hd hA hk hx hy
  have hl : cycle s f < 2^(H*(2*K)) := by
    rw [pow_mul]
    exact ha.trans_le ((Nat.pow_le_pow_left hB _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega)))
  have h := absorb_gap (hc.positive hx) hl hb hw
  exact ⟨h,(hc.back (dvd_mul_of_dvd_left h i) hx).2⟩

theorem stride_forward (hint : ∀ j, s.b ∣ s.num j)
    (hf : f ∣ s.term t) (hc : cycle s f ∣ w) (i : ℕ) :
    f ∣ s.term (t+w*i) := by
  have hx := (((cycles.mp (dvd_mul_of_dvd_left hc i)).mul_left
    (10^(s.d+s.step*t))).mul_left s.c).add_right 1
  rw [mul_one,← pow_add,add_assoc s.d,← mul_add] at hx
  exact (Nat.dvd_div_iff_mul_dvd (hint _)).mpr ((hx.dvd_iff (dvd_refl _)).mpr
    ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hf))

/-- Every pair at one of these gaps has the same gcd as the first pair. -/
theorem stride_gcd (hint : ∀ j, s.b ∣ s.num j) (hd : 0 < s.d)
    (hA : 1 < anchorBase s t) (hB : anchorBase s t ≤ 2^H)
    (hk : 0 < k) (hk' : k ≤ K)
    (hw : ∀ p : ℕ, p.Prime → p ∣ k → p^(H*(2*K)) ∣ w) (i : ℕ) :
    Nat.gcd (s.term (t+w*i)) (s.term (t+w*(i+k))) =
      Nat.gcd (s.term t) (s.term (t+w)) := by
  apply Nat.dvd_antisymm
  · let g := Nat.gcd (s.term (t+w*i)) (s.term (t+w*(i+k)))
    have hg : 0 < g := by
      have hq : 0 < s.term (t+w*i) := Nat.pos_of_dvd_of_pos
        (show s.term (t+w*i) ∣ s.num (t+w*i) from Nat.div_dvd_of_dvd (hint _))
        (Nat.succ_pos _)
      exact Nat.gcd_pos_of_pos_left _ hq
    by_cases h : 1 < g
    · obtain ⟨hc,hf⟩ := stride_cycle (i:=i) (f:=g) hint hd hA hB hk hk' hw
        ⟨h,Nat.gcd_dvd_left _ _⟩ ⟨h,Nat.gcd_dvd_right _ _⟩
      exact Nat.dvd_gcd hf (by simpa using stride_forward hint hf hc 1)
    · change g ∣ _
      rw [show g = 1 by omega]
      exact one_dvd _
  · have ha := Nat.gcd_dvd_left (s.term t) (s.term (t+w))
    have hb := Nat.gcd_dvd_right (s.term t) (s.term (t+w))
    have hc := cycles.mpr (extract ((Nat.dvd_div_iff_mul_dvd (hint _)).mp ha)
      ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hb))
    exact Nat.dvd_gcd (stride_forward hint ha hc i) (stride_forward hint ha hc (i+k))

end DecimalFixedPoint.Span
