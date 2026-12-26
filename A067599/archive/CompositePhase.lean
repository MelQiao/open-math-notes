import SameDigits

/-!
# A common residue for the prime factors of a composite denominator

Fix the exponent at a base value plus S times a variable. Modulo p let
p - 1 = s * t, where s divides S, t is coprime to S, and t divides
the order of 10. A single s-th power test then detects solvability.
-/

namespace DecimalFixedPoint.Progression

open OeisA67599

theorem prefix_unique {m n d : ℕ} (hm : fits m d) (hn : fits n d)
    (hm' : m-10 < 10^(d+1)) (hn' : n-10 < 10^(d+1))
    (he : term m d = term n d) : m = n := by
  have unit {l : ℕ} (hf : fits l d) :
      (l-10)*term l d ≡ 1 [MOD 10^(d+1)] := by
    rw [term, Nat.mul_div_cancel' hf,
      show 10*a l*10^d+1 = 1+a l*10^(d+1) by ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have hc := ((coprime_word hm).of_dvd_left (dvd_mul_right 10 (a m))).pow_left (d+1)
  have h₁ := unit hn
  rw [← he] at h₁
  have eq := (Nat.ModEq.cancel_right_of_coprime hc ((unit hm).trans h₁.symm)).eq_of_lt_of_lt
    hm' hn'
  have h₃ := Nat.pos_of_dvd_of_pos hm (by positivity)
  have h₄ := Nat.pos_of_dvd_of_pos hn (by positivity)
  omega

theorem composite_local {p S s t A j : ℕ} (hp : p.Prime) (h10 : ¬p ∣ 10)
    (he : p-1 = s*t) (hs : s ∣ S) (hc : S.Coprime t)
    (ho : t ∣ orderOf (10 : ZMod p))
    (hw : ∃ w : ZMod p, (A : ZMod p)*10^j*w^s+1 = 0) :
    ∃ k : ℕ, k < t ∧ ∀ z : ℕ, p ∣ A*10^(j+S*z)+1 ↔ z ≡ k [MOD t] := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : t ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    have := hp.one_lt
    omega
  have : NeZero t := ⟨ht⟩
  have hten : (10 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 10 p).mp h10
  let b := (10 : ZMod p)^S
  have hb : IsPrimitiveRoot b t := by
    constructor
    · unfold b
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
      apply (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hten)).trans
      rw [he]
      exact Nat.mul_dvd_mul_right hs t
    · intro i hi
      unfold b at hi
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one] at hi
      exact hc.symm.dvd_of_dvd_mul_left (ho.trans hi)
  obtain ⟨w, hw⟩ := hw
  let c : ZMod p := (A : ZMod p)*10^j
  change c*w^s+1 = 0 at hw
  have hc' : c ≠ 0 := by intro h; simp [h] at hw
  have hw' : w ≠ 0 := by
    have hsn : s ≠ 0 := by
      intro h
      rw [h, zero_mul] at he
      have := hp.one_lt
      omega
    intro h
    simp [h, zero_pow hsn] at hw
  obtain ⟨k,hk,heq⟩ := hb.eq_pow_of_pow_eq_one
    (show (w^s)^t = 1 by rw [← pow_mul, ← he, ZMod.pow_card_sub_one_eq_one hw'])
  rw [← heq] at hw
  have hfin : IsOfFinOrder b := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨t, Nat.pos_of_ne_zero ht, hb.pow_eq_one⟩
  have horder : orderOf b = t :=
    Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr hb.pow_eq_one)
      (hb.dvd_of_pow_eq_one _ (pow_orderOf_eq_one b))
  refine ⟨k,hk,fun z => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_add, pow_mul, ← mul_assoc]
  change c*b^z+1 = 0 ↔ _
  rw [← hw, add_left_inj, mul_right_inj' hc', hfin.pow_eq_pow_iff_modEq, horder]

end DecimalFixedPoint.Progression
