import PrimitivePrefix
import Mathlib.Tactic.Ring

/-!
# The two parity classes at a primitive-root prefix

The phase of the first usable length need not be computed. The two
possible parities of the exponent are covered by one product. Each
factor, when hit, selects a single class for the step in the index.
-/

namespace DecimalFixedPoint.Progression

open OeisA67599

def paired (A j : ℕ) := (A*100^j+1)*(10*A*100^j+1)

theorem paired_dvd {m d : ℕ} (hd : fits m d) :
    term m d ∣ paired (a m) ((d+1)/2) := by
  have he : (m-10)*term m d = 10*a m*10^d+1 := Nat.mul_div_cancel' hd
  have hn : term m d ∣ a m * 10^(d+1)+1 := by
    rw [show a m * 10^(d+1)+1 = (m-10)*term m d by rw [he, pow_succ]; ring]
    exact dvd_mul_left _ _
  let j := (d+1)/2
  have hw : 100^j = (10:ℕ)^(2*j) := by rw [pow_mul]; rfl
  change term m d ∣ (a m*100^j+1)*(10*a m*100^j+1)
  rw [hw]
  rcases (show d+1 = 2*j ∨ d+1 = 2*j+1 by unfold j; omega) with h|h
  · rw [h] at hn
    exact dvd_mul_of_dvd_left hn _
  · rw [h, pow_succ] at hn
    apply dvd_mul_of_dvd_right _ _
    rw [show 10*a m*10^(2*j)+1 = a m*(10^(2*j)*10)+1 by ring]
    exact hn

theorem paired_index (r h t : ℕ) : (r+2*h*t+1)/2 = (r+1)/2+h*t := by
  rw [mul_assoc]
  omega

/-- For either coefficient A or 10*A the period is exactly k / gcd k h. -/
theorem hit_class {p h A j t : ℕ} (hp : p.Prime) (hl : 5 < p) (hh : 0 < h)
    (hit : p ∣ A*100^(j+h*t)+1) (s : ℕ) :
    let k := orderOf (100 : ZMod p)
    p ∣ A*100^(j+h*s)+1 ↔ s ≡ t [MOD k / Nat.gcd k h] := by
  have : Fact p.Prime := ⟨hp⟩
  have h10 : (10 : ZMod p) ≠ 0 := by
    have hnd : ¬p ∣ 10 := by
      rw [show 10 = 2*5 by decide]
      intro ht
      rcases hp.dvd_mul.mp ht with h2|h5
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
      have := Nat.le_of_dvd (by decide : 0 < 5) h5
      omega
    simpa using mt (ZMod.natCast_eq_zero_iff 10 p).mp hnd
  have h100 : (100 : ZMod p) ≠ 0 := by
    rw [show (100 : ZMod p) = 10^2 by norm_num]
    exact pow_ne_zero 2 h10
  let b := (100 : ZMod p)^h
  let c := (A : ZMod p)*100^j
  have hfinite : IsOfFinOrder b := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p-1, by omega, ZMod.pow_card_sub_one_eq_one (pow_ne_zero _ h100)⟩
  have he (i : ℕ) : p ∣ A*100^(j+h*i)+1 ↔ c*b^i+1 = 0 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_add, pow_mul, ← mul_assoc]
  have ht := (he t).mp hit
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at ht
    exact one_ne_zero ht
  dsimp only
  rw [he, ← orderOf_pow' _ hh.ne', ← hfinite.pow_eq_pow_iff_modEq]
  exact ⟨fun hs => mul_left_cancel₀ hc (add_right_cancel (hs.trans ht.symm)),
    fun hs => by rw [hs]; exact ht⟩

/-- If h has no small prime divisor and the residual period is short,
the latter is determined by k alone. -/
theorem short_period_unique {k y h h' : ℕ} (hk : 0 < k)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ h → y < p)
    (hrough' : ∀ p : ℕ, p.Prime → p ∣ h' → y < p)
    (hs : k / Nat.gcd k h ≤ y) (hs' : k / Nat.gcd k h' ≤ y) :
    Nat.gcd k h = Nat.gcd k h' ∧ k / Nat.gcd k h = k / Nat.gcd k h' := by
  have aux {u v : ℕ} (hr : ∀ p : ℕ, p.Prime → p ∣ u → y < p)
      (ht : k / Nat.gcd k v ≤ y) : Nat.gcd k u ∣ Nat.gcd k v := by
    have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left k v)
    have hpos : 0 < k / Nat.gcd k v := by
      by_contra! ha
      rw [Nat.eq_zero_of_le_zero ha, zero_mul] at hmul
      omega
    have hc : (Nat.gcd k u).Coprime (k / Nat.gcd k v) := by
      apply Nat.coprime_of_dvd
      intro p hp hu hv
      exact (hr p hp (hu.trans (Nat.gcd_dvd_right k u))).not_ge
        ((Nat.le_of_dvd hpos hv).trans ht)
    apply hc.dvd_of_dvd_mul_left
    rw [hmul]
    exact Nat.gcd_dvd_left _ _
  have he := Nat.dvd_antisymm (aux hrough hs') (aux hrough' hs)
  exact ⟨he, by rw [he]⟩

/-- The exact remaining threshold for a proof by exclusion of small divisors.
This implication does not assume any distribution estimate. -/
theorem paired_threshold {m d y : ℕ} (hd : fits m d) (hm : 2 ≤ m)
    (hq : m < term m d) (hs : ∀ p : ℕ, p.Prime → p ≤ y →
      ¬ p ∣ paired (a m) ((d+1)/2))
    (hsize : term m d < (y+1)^2) (hlen : (Nat.digits 10 (term m d)).length = d) :
    (term m d).Prime ∧ a (m * term m d) = m * term m d := by
  have hp : (term m d).Prime := by
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (show 0 < term m d by omega) hnp
    have hmin : (term m d).minFac ≤ y := by
      by_contra! h
      exact (hsq.trans_lt hsize).not_ge
        (Nat.pow_le_pow_left (show y+1 ≤ (term m d).minFac by omega) _)
    exact hs _ (Nat.minFac_prime (by omega)) hmin
      ((Nat.minFac_dvd _).trans (paired_dvd hd))
  refine ⟨hp, (last_prime_iff hm hp (fun _ hi =>
    lt_of_le_of_lt (Nat.le_of_mem_primeFactors hi) hq)).mpr ?_⟩
  rw [shift, hlen]
  exact Nat.mul_div_cancel' hd

end DecimalFixedPoint.Progression
