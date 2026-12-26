import PhaseRoots

/-! # A divisor at a rational index must divide one fixed integer -/

namespace DecimalFixedPoint.Span

open Rays

variable {t f k : ℕ}

private theorem seventh (x : ℕ) : x+1 ∣ x^7+1 := by
  have h := (show Odd 7 from ⟨3,rfl⟩).add_dvd_pow_add_pow (x:ℤ) 1
  rw [one_pow] at h
  exact_mod_cast h

private theorem firstBack (hf : 2177*f ∣ first.num t)
    (hu : 10^(930*(7*t+5)) ≡ 1 [MOD 2177*f]) :
    f ∣ (37^7*10^19+1)/2177 := by
  rw [Nat.dvd_div_iff_mul_dvd (by decide +kernel : 2177 ∣ 37^7*10^19+1)]
  have h : first.num t = 37*10^(667+930*t)+1 := by
    change 370*10^(666+930*t)+1 = _
    rw [show 667+930*t=1+(666+930*t) by omega,pow_add (10:ℕ) 1,← mul_assoc]
    rfl
  rw [h] at hf
  have ht := hf.trans (seventh _)
  rw [mul_pow,← pow_mul,show (667+930*t)*7=19+930*(7*t+5) by omega,pow_add] at ht
  have ha := ((hu.mul_left (10^19)).mul_left (37^7)).add_right 1
  rw [mul_one] at ha
  exact (ha.dvd_iff (dvd_refl _)).mp ht

private theorem secondBack (hf : 2391*f ∣ second.num t)
    (hu : 10^(199*(t+1)) ≡ 1 [MOD 2391*f]) :
    f ∣ (74+10^62)/(2391*2) := by
  have h : second.num t = 74*10^(137+199*t)+1 := by
    change 740*10^(136+199*t)+1 = _
    rw [show 137+199*t=1+(136+199*t) by omega,pow_add (10:ℕ) 1,← mul_assoc]
    rfl
  rw [h] at hf
  have ht := dvd_mul_of_dvd_left hf (10^62)
  rw [add_mul,one_mul,mul_assoc,← pow_add,show 137+199*t+62=199*(t+1) by omega] at ht
  have ha := (hu.mul_left 74).add_right (10^62)
  rw [mul_one] at ha
  have hd := (ha.dvd_iff (dvd_refl _)).mp ht
  have hc : Nat.Coprime 2 f := by
    apply Nat.Coprime.coprime_dvd_right ((dvd_mul_left f 2391).trans hf)
    rw [show 74=2*37 by decide,mul_assoc,mul_comm 2,add_comm]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  have hg : f ∣ (74+10^62)/2391 :=
    (Nat.dvd_div_iff_mul_dvd (by decide +kernel : 2391 ∣ 74+10^62)).mpr hd
  exact hc.symm.dvd_of_dvd_mul_left hg

theorem far37 (hk : k.Coprime 233233) (hv : k ∣ 7*t+5) :
    Nat.Coprime (first.term t) (first.term (t+k)) := by
  let f := Nat.gcd (first.term t) (first.term (t+k))
  have hf : 2177*f ∣ first.num t :=
    (Nat.dvd_div_iff_mul_dvd (first_integral t)).mp (Nat.gcd_dvd_left _ _)
  have he : 10^(930*k) ≡ 1 [MOD 2177*f] := extract (s:=first) hf
    ((Nat.dvd_div_iff_mul_dvd (first_integral _)).mp (Nat.gcd_dvd_right _ _))
  have hw : 10^(930*(7*t+5)) ≡ 1 [MOD 2177*f] :=
    (cycles (s:=first) (f:=f) (k:=7*t+5)).mp
      (((cycles (s:=first) (f:=f) (k:=k)).mpr he).trans hv)
  exact coprime37 hk f (firstBack hf hw) (he.of_dvd (dvd_mul_left _ _))

theorem far74 (hk : k.Coprime 2) (hv : k ∣ t+1) :
    Nat.Coprime (second.term t) (second.term (t+k)) := by
  let f := Nat.gcd (second.term t) (second.term (t+k))
  have hf : 2391*f ∣ second.num t :=
    (Nat.dvd_div_iff_mul_dvd (second_integral t)).mp (Nat.gcd_dvd_left _ _)
  have he : 10^(199*k) ≡ 1 [MOD 2391*f] := extract (s:=second) hf
    ((Nat.dvd_div_iff_mul_dvd (second_integral _)).mp (Nat.gcd_dvd_right _ _))
  have hw : 10^(199*(t+1)) ≡ 1 [MOD 2391*f] :=
    (cycles (s:=second) (f:=f) (k:=t+1)).mp
      (((cycles (s:=second) (f:=f) (k:=k)).mpr he).trans hv)
  exact coprime74 hk f (secondBack hf hw) (he.of_dvd (dvd_mul_left _ _))

end DecimalFixedPoint.Span
