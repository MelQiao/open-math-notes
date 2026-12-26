import PowerTable
import PowerSound

/-! # A power of a prime-pair numerator can match only its original prefix -/

namespace DecimalFixedPoint.PowerRead

open OeisA67599 Progression

variable {m d A S C D H j : ℕ}

private theorem short_zero (h : bad S C=true) (hc : 0<C) : ¬1000 ∣ C := by
  intro ht
  have h₁ : C%10=0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 10∣1000) ht)
  have h₂ : C%100=0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 100∣1000) ht)
  have h₃ := Nat.mod_eq_zero_of_dvd ht
  unfold bad at h
  rw [other] at h
  simp only [width,h₁,h₂,h₃,Bool.cond_eq_ite,Nat.beq_eq,if_neg hc.ne',
    show Nat.ble 10 (10*0)=false by decide,show Nat.ble 100 (10*0)=false by decide,
    show Nat.ble 1000 (10*0)=false by decide,Bool.false_and,if_false,Bool.false_or,
    Bool.false_eq_true] at h

private theorem power_form (ha : A=37 ∨ A=74)
    (he : C*10^H=(A*10^D)^j) : H≤D*j ∧ C=A^j*10^(D*j-H) := by
  rw [mul_pow,← pow_mul] at he
  have hh : H≤D*j := by
    by_contra! h
    have ht : 10 ∣ A^j := by
      apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0<10^(D*j))
      rw [←he,←pow_succ']
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 h) _
    have := Nat.prime_five.dvd_of_dvd_pow (dvd_trans (by decide : 5∣10) ht)
    omega
  refine ⟨hh,Nat.eq_of_mul_eq_mul_right (by positivity : 0<10^H) ?_⟩
  rw [mul_assoc,←pow_add,Nat.sub_add_cancel hh,he]

theorem unique (hd : fits m d) (hl : 10*a m < m-10) (hu : m-10≤100*a m)
    (hm : m≤10^256) (ha : A=37 ∨ A=74) (hs : a S=A) (ht : test A S=true)
    (hj : Odd j) (he : a m*10^H=(A*10^D)^j) : m=S ∧ H=D := by
  obtain ⟨hD,hc⟩ := power_form ha he
  have hx : A^j≤a m := by
    rw [hc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hm' : m=S := by
    by_contra hne
    have hh := possible hd hl hu hm hne
    have h₁ := Nat.pow_le_pow_left (show 10≤A by omega) j
    have h₂ : j≤256 :=
      (Nat.pow_le_pow_iff_right (by decide : 1<10)).mp (by omega)
    have h₃ : D*j-H<3 := by
      by_contra! h
      have h₄ := Nat.pow_dvd_pow 10 h
      have h₅ : 0<A^j := pow_pos (by omega) _
      apply short_zero hh (by omega)
      rw [hc]
      exact dvd_mul_of_dvd_right h₄ _
    have hw := alone ht hj h₂ h₃ (by omega : a m≤10^256) hc
    exact Bool.false_ne_true (hw.symm.trans hh)
  rw [hm',hs] at he hx
  have h₁ : j≤1 :=
    (Nat.pow_le_pow_iff_right (show 1<A by omega)).mp (by rwa [pow_one])
  have hj' : j=1 := by obtain ⟨i,hi⟩ := hj;omega
  rw [hj',pow_one] at he
  exact ⟨hm',Nat.pow_right_injective (by decide : 2≤10)
    (Nat.eq_of_mul_eq_mul_left (by omega : 0<A) he)⟩

end DecimalFixedPoint.PowerRead
