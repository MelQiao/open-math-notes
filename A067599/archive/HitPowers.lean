import PrimitivePrefix
import Mathlib.Tactic.Ring

/-! # Power residues and non-recurrence of a divisor at another exponent -/

namespace DecimalFixedPoint.Progression

open OeisA67599

theorem term_hit {m d f : ℕ} (hd : fits m d) (hf : f ∣ term m d) :
    f ∣ a m*10^(d+1)+1 := by
  rw [show a m*10^(d+1) = 10*a m*10^d by ring, ← Nat.mul_div_cancel' hd]
  exact dvd_mul_of_dvd_right hf _

/-- Reducing the exponent modulo s keeps the required s-th power residue.
Even a composite divisor can be used as the modulus. -/
theorem hit_power {A n f : ℕ} (hit : f ∣ A*10^n+1) (s : ℕ) :
    ∃ z : ZMod f, z^s = -(A : ZMod f)*10^(n%s) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] at hit
  let x := (10 : ZMod f)^(n/s)
  let y := -(A : ZMod f)*10^(n%s)
  have hxy : y*x^s = 1 := by
    unfold x y
    rw [← pow_mul, mul_comm (n/s), mul_assoc, ← pow_add, Nat.mod_add_div,
      neg_mul, eq_neg_of_add_eq_zero_left hit, neg_neg]
  cases s with
  | zero => exact ⟨1, by simpa [y] using hxy.symm⟩
  | succ s =>
    refine ⟨y*x^s, ?_⟩
    change (y*x^s)^(s+1) = y
    rw [mul_pow, pow_succ y, mul_comm (y^s), mul_assoc,
      ← pow_mul, mul_comm s (s+1), pow_mul, ← mul_pow, hxy, one_pow, mul_one]

theorem hit_orbit {A n p : ℕ} (hp : p.Prime) (hh : ¬p ∣ 10)
    (hit : p ∣ A*10^n+1) (j : ℕ) :
    p ∣ A*10^j+1 ↔ j ≡ n [MOD orderOf (10 : ZMod p)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hx : (10 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 10 p).mp hh
  have hfin : IsOfFinOrder (10 : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1, by have := hp.one_lt; omega,
      ZMod.pow_card_sub_one_eq_one hx⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] at hit ⊢
  have ha : (A : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_add] at hit
    exact one_ne_zero hit
  rw [← hfin.pow_eq_pow_iff_modEq]
  exact ⟨fun h => mul_left_cancel₀ ha (add_right_cancel (h.trans hit.symm)),
    fun h => by rw [h]; exact hit⟩

theorem unique_hit {m d p j : ℕ} (hd : fits m d) (hp : p.Prime) (hf : p ∣ term m d)
    (hlen : d+1 < orderOf (10 : ZMod p)) (hj : j < orderOf (10 : ZMod p))
    (hit : p ∣ a m*10^j+1) : j = d+1 := by
  have h10 : ¬p ∣ 10 := by
    intro h
    have he := ((coprime_word hd).of_dvd_left (dvd_mul_of_dvd_left h _)).of_dvd_right hf
    exact (Nat.coprime_primes hp hp).mp he rfl
  have he := (hit_orbit hp h10 (term_hit hd hf) j).mp hit
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hlen] at he

end DecimalFixedPoint.Progression
