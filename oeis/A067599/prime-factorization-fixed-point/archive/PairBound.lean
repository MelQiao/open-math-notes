import TwoPrimes

/-! # Explicit Fermat witnesses -/
namespace DecimalFixedPoint
private def modPower (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | k+1, e => ((modPower n k (e / 16))^16 * 2^(e%16)) % n

private theorem modPower_eq (n k e : ℕ) (he : e < 16^k) : modPower n k e = 2^e % n := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    subst e
    simp [modPower]
  | succ k ih =>
    have hd : e / 16 < 16^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact he
    rw [modPower, ih _ hd]
    have hs : 2^(e/16) % n ≡ 2^(e/16) [MOD n] := Nat.mod_modEq _ _
    have ht := (hs.pow 16).mul_right (2^(e%16))
    rw [← pow_mul, ← pow_add, Nat.div_add_mod'] at ht
    exact ht

private theorem composite {n k : ℕ} (hn : 2 < n) (hk : n-1 < 16^k)
    (h : modPower n k (n-1) ≠ 1) : ¬n.Prime := by
  intro hp
  have hc : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h2
    have := hp.eq_one_or_self_of_dvd _ h2
    omega)
  have hv := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  apply h
  rw [modPower_eq _ _ _ hk]
  exact Eq.trans hv (Nat.mod_eq_of_lt (by omega : 1 < n))


private def reject (f d n : ℕ) : Bool :=
  if f = 0 then
    decide (2 < n ∧ n-1 < 16^d ∧ modPower n d (n-1) ≠ 1)
  else
    decide (1 < f ∧ f < n ∧ n % f = 0)

private theorem reject_sound {f d n : ℕ} (h : reject f d n = true) : ¬n.Prime := by
  unfold reject at h
  split at h
  · rw [decide_eq_true_eq] at h
    exact composite h.1 h.2.1 h.2.2
  · rw [decide_eq_true_eq] at h
    intro hp
    have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h.2.2)
    omega

-- Zero in the table indicates a base-2 Fermat witness.
private def divisors37 : List ℕ := [
  0, 31784747, 249328218647, 103463, 82123913, 147985739237, 17163722909, 357350963,
  199, 3899635716437, 367]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 11000 in
private theorem initial37 : ∀ t : Fin 11,
    let d := 666 + 930 * t.val
    reject (divisors37[t.val]?.getD 0) d ((370*10^d+1)/2177) = true := by
  decide +kernel

-- Zero in the table indicates a base-2 Fermat witness.
private def divisors74 : List ℕ := [
  7, 1550449, 13, 0, 631, 73, 7, 167,
  13, 16328586722251, 59513, 83, 7, 23, 13, 2333,
  521, 0, 7, 29, 13, 73, 17, 31,
  7, 1009, 13, 55717, 0, 73, 7, 104306651,
  13, 11317, 0, 23, 7, 73, 13, 379,
  78794707, 67, 7, 4157, 13, 73, 0, 29,
  7, 659]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 11000 in
private theorem initial74 : ∀ t : Fin 50,
    let d := 136 + 199 * t.val
    reject (divisors74[t.val]?.getD 0) d ((740*10^d+1)/2391) = true := by
  decide +kernel


private theorem compare_power {q c s b d bound : ℕ} (hc : 1 ≤ c) (hb : b ≤ s)
    (hd : bound ≤ d) (he : b*q = c*10^d+1) : 10^bound ≤ s*q := by
  calc
    _ ≤ 10^d := Nat.pow_le_pow_right (by decide) hd
    _ ≤ c*10^d := Nat.le_mul_of_pos_left _ hc
    _ ≤ c*10^d+1 := Nat.le_succ _
    _ = b*q := he.symm
    _ ≤ _ := Nat.mul_le_mul_right _ hb

/-- No fixed point with two distinct prime divisors has at most 10,000 digits. -/
theorem ten_thousand_digits {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1 ≤ u) (hv : 1 ≤ v) (he : OeisA67599.a (p^u*q^v) = p^u*q^v) :
    10^10000 ≤ p^u*q^v := by
  obtain ⟨rfl, cases⟩ := (classify hp hq hlt hu hv).mp he
  rw [pow_one q]
  rcases cases with ⟨rfl,rfl,t,ht⟩ | ⟨rfl,rfl,t,ht⟩
  · have ht' : 11 ≤ t := by
      by_contra! h
      have no := reject_sound (initial37 ⟨t,h⟩)
      apply no
      change Nat.Prime ((370*10^(666+930*t)+1)/2177)
      rwa [← ht, Nat.mul_div_cancel_left q (by decide)]
    exact compare_power (bound := 10000) (by decide) (by decide) (by omega) ht
  · have ht' : 50 ≤ t := by
      by_contra! h
      have no := reject_sound (initial74 ⟨t,h⟩)
      apply no
      change Nat.Prime ((740*10^(136+199*t)+1)/2391)
      rwa [← ht, Nat.mul_div_cancel_left q (by decide)]
    exact compare_power (bound := 10000) (by decide) (by decide) (by omega) ht

end DecimalFixedPoint
