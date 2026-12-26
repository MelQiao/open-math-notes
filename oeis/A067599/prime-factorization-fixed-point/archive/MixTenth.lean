import MixExact
import PowerOrder

/-! # Mixed periods that divide ten times an arbitrary integer prime to ten -/

namespace DecimalFixedPoint.Span.Tenth

open Rays

variable {f t N : ℕ}

private theorem num (i : ℕ) : second.num i = 74*10^(137+199*i)+1 := by
  change 740*10^(136+199*i)+1 = _
  rw [show 137+199*i=1+(136+199*i) by omega, pow_add (10:ℕ) 1,← mul_assoc]
  rfl

private theorem hundred {u n : ℕ} (h : n ∣ u+1) : u^100 ≡ 1 [MOD n] := by
  have hh := Nat.modEq_zero_iff_dvd.mpr h
  have hu := hh.mul_left u
  rw [mul_add,mul_one,mul_zero,← pow_two] at hu
  have h₂ : u^2 ≡ 1 [MOD n] :=
    Nat.ModEq.add_right_cancel' u (hu.trans (by rw [add_comm];exact hh.symm))
  simpa only [← pow_mul,one_pow] using h₂.pow 50

theorem reduce_to_C (hf : 2391*f ∣ second.num t)
    (ht : 10^(199*(10*(10*t+7))) ≡ 1 [MOD 2391*f]) : f ∣ C := by
  rw [num] at hf
  have hh := (hundred hf).mul_right (10^230)
  rw [mul_pow,← pow_mul,mul_assoc,← pow_add,one_mul,
    show (137+199*t)*100+230=199*(10*(10*t+7)) by omega] at hh
  have hx := ht.mul_left (74^100)
  rw [mul_one] at hx
  have hw := hx.symm.trans hh
  rw [cert.1] at hw
  have hz := (Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mp hw
  rw [Nat.add_sub_cancel_left] at hz
  have hc : Nat.Coprime 2 f := by
    apply Nat.Coprime.coprime_dvd_right ((dvd_mul_left f 2391).trans hf)
    rw [show 74=2*37 by decide,mul_assoc,mul_comm 2,add_comm]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  exact (hc.symm.pow_right 100).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2391) hz)

private theorem transport {a b n : ℕ} (hp : 10^a ≡ 10^b [MOD n])
    (hc : Nat.Coprime n (74*10^(137+b)+1)) : Nat.Coprime n (74*10^(137+a)+1) := by
  have hb := ((hp.mul_left (10^137)).mul_left 74).add_right 1
  rw [← pow_add,← pow_add] at hb
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,hb.gcd_eq,Nat.gcd_comm]
  exact hc

theorem reject (ht : t ≡ 1 [MOD 10^7]) (hm : M ∣ 10*t+7) :
    Nat.Coprime C (second.num t) := by
  obtain ⟨_,_,hc,hu,hv⟩ := cert
  have he : t ≡ U [MOD 10^7*M] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul (hc.symm.pow_left 7)]
    refine ⟨ht.trans hu.symm, Nat.ModEq.cancel_left_of_coprime hc ?_⟩
    exact Nat.ModEq.add_right_cancel' 7
      ((Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm)
  have hp := PowerOrder.raise far_period (he.mul_left' 199)
  rw [num]
  exact transport hp far_clear

theorem far (ht : t ≡ 1 [MOD 10^7]) (hn : M*N ∣ 10*t+7)
    (hf : f ∣ second.term t) (hk : cycle second f ∣ 10*N) : f = 1 := by
  have h₁ : 2391*f ∣ second.num t := (Nat.dvd_div_iff_mul_dvd (second_integral t)).mp hf
  have ha := cycles.mp (hk.trans (Nat.mul_dvd_mul_left 10 ((dvd_mul_left N M).trans hn)))
  have hC := reduce_to_C h₁ ha
  exact ((reject ht ((dvd_mul_right M N).trans hn)).of_dvd_left hC).eq_one_of_dvd
    ((dvd_mul_left f 2391).trans h₁)

end DecimalFixedPoint.Span.Tenth
