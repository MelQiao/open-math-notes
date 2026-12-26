import CrossOrder

/-! # Disjoint large factors up to a million digits -/

namespace DecimalFixedPoint.Diamond

variable {A C D E f w t z : ℕ}

theorem separate (ha : 0 < A) (hc : 0 < C) (hd₀ : 0 < D)
    (ha' : A ≤ 10^w) (hc' : C ≤ 10^w)
    (hd : f ∣ A*10^D+1) (he : f ∣ C*10^E+1)
    (hle : D ≤ E) (he₁ : 2*(w*t+z) ≤ E) (he₂ : E < t*(2*(w*t)+4*z))
    (hp : ∀ v r : ℕ, C*10^E=v^r → r ≤ 1)
    (hne : A*10^D ≠ C*10^E) :
    f ≤ 2*10^(2*(w*t+z)-1) := by
  by_contra! hf
  obtain ⟨r,s,hr,hs,h⟩ := cross ha hc ha' hc' hd he hle he₁ he₂ hf
  have hs' : 0 < s := by
    by_contra! hz
    have ht : 1 < A*10^D :=
      (one_lt_pow₀ (by decide : 1 < (10:ℕ)) hd₀.ne').trans_le (Nat.le_mul_of_pos_left _ ha)
    rw [show s=0 by omega,pow_zero] at h
    exact (one_lt_pow₀ ht hr.ne').ne h.symm
  obtain ⟨v,_,hv⟩ := Nat.exists_eq_pow_of_pow_eq_pow (.inl hr.ne') h
  have hu : r ≤ s := by
    calc
      r = r/r.gcd s * r.gcd s := (Nat.div_mul_cancel (Nat.gcd_dvd_left r s)).symm
      _ ≤ 1*r.gcd s := Nat.mul_le_mul_right _ (hp v _ hv)
      _ ≤ s := by rw [one_mul];exact Nat.le_of_dvd hs' (Nat.gcd_dvd_right _ _)
  rw [show s=r by omega] at h
  exact hne (Nat.pow_left_injective hr.ne' h)

set_option exponentiation.threshold 5200 in
theorem million (ha : 0 < A) (hc : 0 < C) (hd₀ : 0 < D)
    (ha' : A ≤ 10^13) (hc' : C ≤ 10^13)
    (hd : f ∣ A*10^D+1) (he : f ∣ C*10^E+1)
    (hle : D ≤ E) (hu : E ≤ 1000001)
    (hp : ∀ v r : ℕ, C*10^E=v^r → r ≤ 1)
    (hne : A*10^D ≠ C*10^E) :
    f ≤ 2*10^5099 := by
  by_cases ht : 5100 ≤ E
  · exact separate (w:=13) (t:=196) (z:=2) ha hc hd₀ ha' hc' hd he hle ht
      (by omega) hp hne
  by_cases hl : 390 ≤ E
  · have hx := separate (w:=13) (t:=15) (z:=0) ha hc hd₀ ha' hc' hd he hle hl
      (by omega) hp hne
    exact hx.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right
      (by decide : 0 < 10) (by decide : 2*(13*15+0)-1 ≤ 5099)))
  apply (Nat.le_of_dvd (by positivity) he).trans
  rw [two_mul]
  apply Nat.add_le_add _ (Nat.one_le_pow _ _ (by decide))
  apply (Nat.mul_le_mul_right _ hc').trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 242400 in
theorem long_range (ha : 0 < A) (hc : 0 < C) (hd₀ : 0 < D)
    (ha' : A ≤ 10^13) (hc' : C ≤ 10^13)
    (hd : f ∣ A*10^D+1) (he : f ∣ C*10^E+1)
    (hle : D ≤ E) (hu : E < 2258385098)
    (hp : ∀ v r : ℕ, C*10^E=v^r → r ≤ 1)
    (hne : A*10^D ≠ C*10^E) :
    f < 10^242318 := by
  have hbig : 2*10^242317 < 10^242318 := by
    rw [show 242318=242317+1 by rfl,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by decide : 2 < 10) (by positivity)
  apply lt_of_le_of_lt _ hbig
  by_cases ht : 242318 ≤ E
  · exact separate (w:=13) (t:=9319) (z:=12) ha hc hd₀ ha' hc' hd he hle ht hu hp hne
  exact (million ha hc hd₀ ha' hc' hd he hle (by omega) hp hne).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by decide)))

end DecimalFixedPoint.Diamond
