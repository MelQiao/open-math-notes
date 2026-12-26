import PrefixPeriod
import Mathlib.Data.Nat.ChineseRemainder

/-! # Lift the discriminant through every multiplicity, without a square-free hypothesis -/

namespace DecimalFixedPoint.Period

private theorem next_power {p m x : ℕ} (hp : p.Prime) (hc : C < p)
    (hd : p ∣ m) (hx : x^2 ≡ C [MOD m]) :
    ∃ y : ℕ, y^2 ≡ C [MOD p*m] := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p) ≠ 0 := by
    have hl : 2 < C := by decide
    have h : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (hl.trans hc)
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff _ p).mp h
  have hx0 : (x : ZMod p) ≠ 0 := by
    have ha := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hx.of_dvd hd)
    intro he
    rw [Nat.cast_pow,he,zero_pow (by decide : 2 ≠ 0)] at ha
    exact Nat.not_dvd_of_pos_of_lt C_prime.pos hc ((ZMod.natCast_eq_zero_iff _ _).mp ha.symm)
  obtain ⟨w,hw⟩ := Nat.modEq_iff_dvd.mp hx
  rw [Nat.cast_pow] at hw
  let k := (((2:ZMod p)*x)⁻¹ * w).val
  have hk : (p:ℤ) ∣ w-2*(x:ℤ)*k-m*(k:ℤ)^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hm := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast
    rw [hm, show (k:ZMod p) = _ from ZMod.natCast_zmod_val _,
      ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero h2 hx0), one_mul, sub_self, zero_mul, sub_zero]
  obtain ⟨b,hb⟩ := hk
  refine ⟨x+m*k,Nat.modEq_iff_dvd.mpr ⟨b, ?_⟩⟩
  push_cast
  linear_combination hw + (m:ℤ)*hb

private theorem square_aux {t d : ℕ} (hd : d ∣ denom t) (hd0 : 0 < d) :
    ∃ x : ℕ, x^2 ≡ C [MOD d] := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · subst d
      exact ⟨0,by decide⟩
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m,rfl⟩ := hpd
    have hpm : p ∣ denom t := dvd_trans (dvd_mul_right _ _) hd
    have hm0 := Nat.pos_of_mul_pos_left hd0
    have hlt : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm0
    obtain ⟨x,hx⟩ := ih m hlt (dvd_trans (dvd_mul_left _ _) hd) hm0
    by_cases hm : p ∣ m
    · exact next_power hp (larger hp hpm) hm hx
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨z,hz⟩ := disc_square hp hpm
    have hzp : z.val^2 ≡ C [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_pow,ZMod.natCast_zmod_val,pow_two,hz]
    have co := hp.coprime_iff_not_dvd.mpr hm
    obtain ⟨y,h1,h2⟩ := Nat.chineseRemainder co z.val x
    exact ⟨y,(Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(h1.pow 2).trans hzp,(h2.pow 2).trans hx⟩⟩

theorem denom_pos (t : ℕ) : 0 < denom t := by
  have h := denom_three t
  unfold Nat.ModEq at h
  omega

theorem root_disc (t : ℕ) : ∃ x : ℕ, x^2 ≡ C [MOD denom t] :=
  square_aux (dvd_refl _) (denom_pos t)

#print axioms root_disc

end DecimalFixedPoint.Period
