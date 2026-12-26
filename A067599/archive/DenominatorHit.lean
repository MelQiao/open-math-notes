import HitStride
import Mathlib.Tactic.Ring

/-!
# A prime equal to the denominator

After division the terms move by a constant modulo the denominator.
This handles the case where cancellation of the denominator is unavailable.
-/

namespace DecimalFixedPoint.Progression

theorem denominator_walk {m r H w : ℕ} (hd : ∀ i, fits m (r+H*i))
    (hw : 10^H = 1+(m-10)*w) (t : ℕ) :
    term m (r+H*t) + t*w ≡ term m r [MOD m-10] := by
  have hm : 0 < m-10 := (period_bounds (hd 0)).1.trans_le (period_bounds (hd 0)).2
  have hc : 10^H ≡ 1 [MOD m-10] := by
    rw [hw, mul_comm (m-10)]
    exact (Nat.ModEq.mul_left w (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (m-10)))).add_left 1
      |>.trans (by rw [mul_zero,add_zero])
  have he (s : ℕ) : (m-10)*term m (r+H*s) = 10*OeisA67599.a m*10^(r+H*s)+1 :=
    Nat.mul_div_cancel' (hd s)
  induction t with
  | zero => rw [mul_zero, add_zero, zero_mul, add_zero]
  | succ t ih =>
    have hs : term m (r+H*(t+1)) + w = 10^H*term m (r+H*t) := by
      apply Nat.eq_of_mul_eq_mul_left hm
      rw [mul_add, he, mul_left_comm (m-10), he, mul_add H, mul_one, ← add_assoc r,
        pow_add (10 : ℕ) (r+H*t), hw]
      ring
    rw [Nat.succ_mul, add_comm (t*w), ← add_assoc, hs]
    exact ((hc.mul_right _).add_right (t*w)).trans (by rwa [one_mul])

theorem denominator_stride {m r H w t : ℕ} (hp : (m-10).Prime)
    (hd : ∀ i, fits m (r+H*i)) (hw : 10^H = 1+(m-10)*w)
    (ht : m-10 ∣ term m (r+H*t)) (s : ℕ) :
    m-10 ∣ term m (r+H*s) ↔ m-10 ∣ w ∨ s ≡ t [MOD m-10] := by
  have hst := (denominator_walk hd hw s).trans (denominator_walk hd hw t).symm
  have ht0 := (Nat.modEq_zero_iff_dvd.mpr ht).add_right (t*w)
  rw [zero_add] at ht0
  have h := hst.trans ht0
  have hu : m-10 ∣ term m (r+H*s) ↔ s*w ≡ t*w [MOD m-10] := by
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · intro hs
      have hs0 := hs.add_right (s*w)
      rw [zero_add] at hs0
      exact hs0.symm.trans h
    · intro he
      have hc := h.trans he.symm
      exact Nat.ModEq.add_right_cancel' (s*w) (by rwa [zero_add])
  rw [hu]
  constructor
  · intro he
    by_cases h0 : m-10 ∣ w
    · exact Or.inl h0
    exact Or.inr (Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr h0) he)
  · rintro (h0|hs)
    · have hv := Nat.modEq_zero_iff_dvd.mpr h0
      exact (hv.mul_left s).trans (by simpa only [mul_zero] using (hv.mul_left t).symm)
    exact hs.mul_right _

end DecimalFixedPoint.Progression
