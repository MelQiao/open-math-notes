import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Small certificates for insoluble decimal congruences

Given b > c, the congruence c * 10^d + 1 ≡ 0 mod b implies
(b-c)^t * (10^t)^d ≡ 1 mod b. If 10^(g*t) ≡ 1, only g tests
are needed. No cyclicity assumption on the unit group is required.
-/

namespace DecimalFixedPoint.Tri

private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, j => decide (n < j*j ∨ n % j ≠ 0)
  | k+1, j => decide (n < j*j) || (trial n k j && trial n k (j+2^k))

private theorem trial_iff {n k j : ℕ} :
    trial n k j = true →
    ∀ a : ℕ, j ≤ a → a < j + 2^k → a ≤ n.sqrt → ¬a ∣ n := by
  induction k generalizing j with
  | zero =>
    rw [trial,decide_eq_true_eq]
    intro h a hlo hhi hsq hd
    have ha : a = j := by omega
    subst a
    exact (h.resolve_left (Nat.not_lt.mpr (Nat.le_sqrt.mp hsq))) (Nat.mod_eq_zero_of_dvd hd)
  | succ k ih =>
    rw [trial,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rintro (hs | ⟨h₁,h₂⟩) a hlo hhi hsq
    · have := Nat.sqrt_lt.mpr hs
      omega
    · rw [pow_succ] at hhi
      rcases lt_or_ge a (j+2^k) with h | h
      · exact ih h₁ a hlo h hsq
      · exact ih h₂ a h (by omega) hsq

private theorem trial_prime {n : ℕ} (hp : n.Prime) (k j : ℕ) (hj : 2 ≤ j) :
    trial n k j = true := by
  induction k generalizing j with
  | zero =>
    rw [trial,decide_eq_true_eq]
    by_cases h : n < j*j
    · exact .inl h
    exact .inr (fun hd => (Nat.prime_def_le_sqrt.mp hp).2 _ hj
      (Nat.le_sqrt.mpr (by omega)) (Nat.dvd_of_mod_eq_zero hd))
  | succ k ih =>
    rw [trial,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact .inr ⟨ih j hj,ih _ (hj.trans (Nat.le_add_right _ _))⟩

def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 65536^2) && trial n 16 2

theorem primeTest_iff {n : ℕ} : primeTest n = true ↔ n.Prime ∧ n < 65536^2 := by
  rw [primeTest,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hl,hu⟩,h⟩
    refine ⟨Nat.prime_def_le_sqrt.mpr ⟨hl,?_⟩,hu⟩
    intro a ha hs
    have := Nat.sqrt_lt'.mpr hu
    exact trial_iff h a ha (by omega) hs
  · rintro ⟨hp,hu⟩
    exact ⟨⟨hp.two_le,hu⟩,trial_prime hp 16 2 (by decide)⟩

def powMod (b x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % b
  | k+1, e => ((powMod b x k (e/16))^16 * x^(e%16)) % b

theorem powMod_eq (b x k e : ℕ) (he : e < 16^k) :
    powMod b x k e = x^e % b := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    subst e
    simp [powMod]
  | succ k ih =>
    have hd : e/16 < 16^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact he
    rw [powMod,ih _ hd]
    have h := ((Nat.mod_modEq (x^(e/16)) b).pow 16).mul_right (x^(e%16))
    rw [← pow_mul, ← pow_add, Nat.div_add_mod'] at h
    exact h

theorem powMod_modEq (b x k e : ℕ) (he : e < 16^k) :
    powMod b x k e ≡ x^e [MOD b] := by
  rw [powMod_eq _ _ _ _ he]
  exact Nat.mod_modEq _ _

private def excludes (b x z : ℕ) : ℕ → Bool
  | 0 => true
  | g+1 => decide ((x*z^g)%b ≠ 1%b) && excludes b x z g

private theorem excludes_sound {b x z g : ℕ} (h : excludes b x z g = true)
    {i : ℕ} (hi : i < g) : ¬ x*z^i ≡ 1 [MOD b] := by
  induction g with
  | zero => omega
  | succ g ih =>
    rw [excludes,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with he | he
    · subst i
      exact h.1
    · exact ih h.2 he

def reject (b c t g : ℕ) : Bool :=
  decide (0 < g ∧ g*t < 16^9 ∧ powMod b 10 9 (g*t) = 1%b) &&
    excludes b (powMod b (b-c) 9 t) (powMod b 10 9 t) g

theorem reject_sound {b c t g d : ℕ} (h : reject b c t g = true) (hc : c ≤ b)
    (hd : b ∣ c*10^d+1) : False := by
  rw [reject,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hg,htg,hpow⟩,hx⟩ := h
  have ht := (Nat.le_mul_of_pos_left t hg).trans_lt htg
  rw [powMod_eq _ _ _ _ htg] at hpow
  have hperiod : (10^t)^g ≡ 1 [MOD b] := by
    rw [← pow_mul, mul_comm]
    exact hpow
  have hunit : (b-c)*10^d ≡ 1 [MOD b] := by
    apply Nat.ModEq.add_left_cancel' (c*10^d)
    rw [← add_mul, Nat.add_sub_of_le hc]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right b _)).trans
      (Nat.modEq_zero_iff_dvd.mpr hd).symm
  have hu := hunit.pow t
  rw [mul_pow, ← pow_mul, mul_comm d t, pow_mul,one_pow] at hu
  have hv := (hperiod.pow (d/g)).mul_left ((10^t)^(d%g))
  rw [← pow_mul (10^t) g (d/g), ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hv
  have hk := (powMod_modEq b (b-c) 9 t ht).mul ((powMod_modEq b 10 9 t ht).pow (d%g))
  exact excludes_sound hx (Nat.mod_lt d hg)
    (hk.trans ((hv.symm.mul_left _).trans hu))

end DecimalFixedPoint.Tri
