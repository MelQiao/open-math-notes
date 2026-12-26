import DenominatorHit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Simultaneous lifts of 10 and the negative word detect a permanent divisor -/

namespace DecimalFixedPoint.Progression

open OeisA67599

private theorem nilpow {p : ℕ} (z : ZMod (p*p)) (hz : z^2 = 0) (r : ℕ) :
    (1-z)^r = 1-r*z := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (r : ZMod (p*p))*hz

theorem denominator_lift {m d P : ℕ} (hP : P = m-10) (hp : P.Prime)
    (hd : fits m d) (hw : (10 : ZMod (P*P))^(P-1) = 1) :
    (-(a m : ZMod (P*P)))^(P-1) = 1 + P*term m d := by
  have he : P * term m d = a m*10^(d+1)+1 := by
    rw [hP, term, Nat.mul_div_cancel' hd, pow_succ]
    ring
  have hs := congrArg (fun z : ℕ => (z : ZMod (P*P))) he
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
  have hp2 : (P : ZMod (P*P))^2 = 0 := by
    rw [pow_two, ← Nat.cast_mul, ZMod.natCast_self]
  let z := (P : ZMod (P*P))*term m d
  have hz : z^2 = 0 := by unfold z; rw [mul_pow, hp2, zero_mul]
  have ha : -(a m : ZMod (P*P))*10^(d+1) = 1-z := by
    unfold z
    rw [hs]; ring
  have hu := congrArg (fun x : ZMod (P*P) => x^(P-1)) ha
  rw [mul_pow, ← pow_mul, mul_comm (d+1), pow_mul, hw, one_pow, mul_one, nilpow z hz] at hu
  have hn : 1 ≤ P := hp.pos
  rw [hu, Nat.cast_sub hn, Nat.cast_one]
  unfold z
  linear_combination -(term m d : ZMod (P*P))*hp2

theorem denominator_both {m d P : ℕ} (hP : P = m-10) (hp : P.Prime)
    (hd : fits m d) (hw : (10 : ZMod (P*P))^(P-1) = 1) :
    P ∣ term m d ↔ (-(a m : ZMod (P*P)))^(P-1) = 1 := by
  rw [denominator_lift hP hp hd hw, add_eq_left, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, Nat.mul_dvd_mul_iff_left hp.pos]

/-- Two consecutive hits suffice, even when 10 has not been assumed primitive. -/
theorem denominator_always {m r P : ℕ} (hP : P = m-10) (hp : P.Prime)
    (hd : ∀ t, fits m (r+(P-1)*t)) :
    ((∀ t, P ∣ term m (r+(P-1)*t)) ↔
      (10 : ZMod (P*P))^(P-1) = 1 ∧ (-(a m : ZMod (P*P)))^(P-1) = 1) ∧
    ∀ t, P ∣ term m (r+(P-1)*t) → P ∣ term m (r+(P-1)*(t+1)) →
      ∀ j, P ∣ term m (r+(P-1)*j) := by
  have ha (t : ℕ) (ht : P ∣ term m (r+(P-1)*t)) :
      P*P ∣ 10*a m*10^(r+(P-1)*t)+1 := by
    have hh := (Nat.dvd_div_iff_mul_dvd (hd t)).mp ht
    rwa [← hP] at hh
  have hb (t : ℕ) (ht : P ∣ term m (r+(P-1)*t))
      (hs : P ∣ term m (r+(P-1)*(t+1))) : (10 : ZMod (P*P))^(P-1) = 1 := by
    have hh := (Nat.modEq_zero_iff_dvd.mpr (ha t ht)).mul_right (10^(P-1))
    rw [add_mul, one_mul, zero_mul, mul_assoc (10*a m), ← pow_add] at hh
    have he := ha (t+1) hs
    rw [Nat.mul_succ, ← add_assoc r] at he
    have hm := Nat.ModEq.add_left_cancel' _ (hh.trans (Nat.modEq_zero_iff_dvd.mpr he).symm)
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  refine ⟨⟨fun hs => ?_, fun h t => (denominator_both hP hp (hd t) h.1).mpr h.2⟩, ?_⟩
  · have hw := hb 0 (hs 0) (hs (0+1))
    exact ⟨hw,(denominator_both hP hp (hd 0) hw).mp (hs 0)⟩
  intro t ht hs j
  have hw := hb t ht hs
  exact (denominator_both hP hp (hd j) hw).mpr ((denominator_both hP hp (hd t) hw).mp ht)

end DecimalFixedPoint.Progression
