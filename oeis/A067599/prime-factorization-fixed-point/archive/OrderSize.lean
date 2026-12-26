import OrderTable

/-! # Explicit bounds on the number and size of the selected primes -/

namespace DecimalFixedPoint.Span

open Finset Rays

variable {s : Series} {t K P : ℕ}

private theorem exp_bound {q : ℕ} (hq : q.Prime) (e : ℕ) :
    e*(q-1) ≤ q^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hi := Nat.le_mul_of_pos_left (q-1) (pow_pos hq.pos e)
    rw [Nat.mul_sub_left_distrib,mul_one] at hi
    rw [Nat.succ_mul,pow_succ]
    have := Nat.le_mul_of_pos_right (q^e) hq.pos
    omega

theorem Support.count (h : Support s t K P) (hint : ∀ i, s.b ∣ s.num i)
    (hd : 0 < s.d) (hk : 0 < K) :
    K^P.primeFactors.card ≤ s.term t := by
  refine (Nat.pow_le_pow_right hk h.few).trans ?_
  rw [← prod_const]
  refine le_trans (b := ∏ f ∈ (s.term t).primeFactors, f)
    (prod_le_prod (fun _ _ => Nat.zero_le _) ?_)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (term_ne_zero hint t)) (Nat.prod_primeFactors_dvd _))
  intro f hf
  have hp := Nat.prime_of_mem_primeFactors hf
  have ht := Nat.dvd_of_mem_primeFactors hf
  obtain ⟨q,_,hc⟩ := h.selects f hp ht
  obtain ⟨e,he,hu⟩ := critical_bound hint hd hp ht hc
  exact (hu.le.trans (exp_bound hc.1 e)).trans he

set_option exponentiation.threshold 2600

theorem Support.large (h : Support s t (2^20) P) (hint : ∀ i, s.b ∣ s.num i)
    (hd : 0 < s.d) (ht : s.term t < 2^2500) {q : ℕ}
    (hq : q.Prime) (hp : q ∣ P) : 4096 < q := by
  obtain ⟨f,hf,hft,hc⟩ := h.used q hq hp
  obtain ⟨e,he,hu⟩ := critical_bound hint hd hf hft hc
  have hq' := he.trans_lt ((Nat.le_of_dvd (Nat.pos_of_ne_zero (term_ne_zero hint t)) hft).trans_lt ht)
  have bound (j : ℕ) (hl : 2^j ≤ q) : j*e < 2500 := by
    have hh := (Nat.pow_le_pow_left hl e).trans_lt hq'
    rw [← pow_mul] at hh
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hh
  by_contra! hn
  by_cases hb : q ≤ 419
  · have := bound 1 (by simpa using hq.two_le)
    have := Nat.mul_le_mul_left e (show q-1 ≤ 418 by omega)
    omega
  by_cases hb' : q ≤ 1024
  · have := bound 8 (by omega)
    have := Nat.mul_le_mul_left e (show q-1 ≤ 1023 by omega)
    omega
  have := bound 10 (by omega)
  have := Nat.mul_le_mul_left e (show q-1 ≤ 4095 by omega)
  omega

/-- A single reference certificate suffices for all finite tests. -/
theorem narrow_of_small {b : ℕ} (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (hs : safe (s.term t) s.step (mass (2^20))) (ht : s.term t < 2^b)
    (hb : b ≤ 2500) :
    ∃ P : ℕ, Support s t (2^20) P ∧ 20*P.primeFactors.card < b ∧
      (∀ q : ℕ, q.Prime → q ∣ P → 4096 < q) ∧ narrow s t (2^20) P := by
  obtain ⟨P,hP⟩ := select_support hint hd hs
  have hc := (hP.count hint hd (by decide)).trans_lt ht
  rw [← pow_mul] at hc
  refine ⟨P,hP,(Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hc,?_,hP.narrow hint hd⟩
  exact fun _ hq hp => hP.large hint hd (ht.trans_le (Nat.pow_le_pow_right (by decide) hb)) hq hp

end DecimalFixedPoint.Span
