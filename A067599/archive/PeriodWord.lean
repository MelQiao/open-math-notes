import PeriodLift

/-! # Finding candidate encodings from the decimal complement of a divisor -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {d m A B V X Y w h j : ℕ}

private theorem lower_upper (hb : 20 < B) (hx : 10 ≤ X)
    (ha : 10*A < B) (ha' : B ≤ 100*A) (he : B*w=A*X+1) :
    0 < w ∧ 10*w ≤ X ∧ X < 100*w := by
  have hw : 0 < w := by by_contra! hh; rw [show w=0 by omega,mul_zero] at he; omega
  refine ⟨hw,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < B by omega)
    linarith only [he,hx,Nat.mul_le_mul_right X (show 10*A+1 ≤ B by omega)]
  apply Nat.lt_of_mul_lt_mul_left (a:=B)
  linarith only [he,Nat.mul_le_mul_right X ha']

private theorem recover (hx : 10 ≤ X) (hbv : B*V+1=X*Y)
    (hw : 0 < w) (hw' : 10*w ≤ X) (he : B*w=A*X+1) :
    w+V%X=X ∧ A+Y=(V/X+1)*B := by
  have h : B*(V+w)=X*(A+Y) := by linarith only [hbv,he]
  have hco : X.Coprime B := by
    apply Nat.coprime_of_dvd'
    intro p _ hd hd'
    have ht := dvd_mul_of_dvd_left hd Y
    rw [← hbv] at ht
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd' V)).mpr ht
  obtain ⟨t,ht⟩ := hco.dvd_of_dvd_mul_left
    (show X ∣ B*(V+w) by rw [h]; exact dvd_mul_right _ _)
  have hp : 0 < t := by
    by_contra! hf
    rw [show t=0 by omega,mul_zero] at ht
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Nat.succ_eq_add_one] at ht
  have hv : V/X=u := Nat.div_eq_of_lt_le (by rw [mul_add,mul_one,mul_comm X] at ht; omega)
    (by rw [mul_comm,← ht]; omega)
  rw [ht] at h
  have h₁ := Nat.mod_add_div V X
  rw [hv] at h₁
  rw [hv]
  constructor
  · rw [mul_add,mul_one] at ht
    omega
  apply Nat.eq_of_mul_eq_mul_left (show 0 < X by omega)
  linear_combination -h

theorem complement (hb : 20 < B) (ha : 10*A < B) (ha' : B ≤ 100*A)
    (hj : 1 ≤ j) (hh : j ≤ h) (hv : B*V+1=10^h) (hd : B ∣ A*10^j+1) :
    ∃ w : ℕ, 0 < w ∧ 10*w ≤ 10^j ∧ 10^j < 100*w ∧
      w+V%10^j=10^j ∧ A+10^(h-j)=(V/10^j+1)*B ∧ B*w=A*10^j+1 ∧
      j ≤ (Nat.digits 10 V).length ∧ j+(Nat.digits 10 B).length ≤ h+1 := by
  obtain ⟨w,hw⟩ := hd
  have hx := Nat.pow_le_pow_right (by decide : 0 < 10) hj
  obtain ⟨h₁,h₂,h₃⟩ := lower_upper hb hx ha ha' hw.symm
  obtain ⟨h₄,h₅⟩ := recover (Y:=10^(h-j)) hx
    (by rw [hv,← pow_add,Nat.add_sub_of_le hh]) h₁ h₂ hw.symm
  refine ⟨w,h₁,h₂,h₃,h₄,h₅,hw.symm,?_,?_⟩
  · have hx' : 10^j=10^(j-1)*10 := by rw [← pow_succ]; congr; omega
    have hle := Nat.mod_le V (10^j)
    have h₆ : 10^(j-1) ≤ V := by omega
    have hh' := (Nat.lt_digits_length_iff (b:=10) (k:=j-1) (by decide) _).mpr h₆
    omega
  have hb' : B ≤ (V/10^j+1)*B := Nat.le_mul_of_pos_left B (Nat.succ_pos (V/10^j))
  have hx' : B < 10^(h-j+1) := by rw [pow_succ]; omega
  have hh' := (Nat.digits_length_le_iff (b:=10) (k:=h-j+1) (by decide) _).mpr hx'
  omega

theorem at_period (hd : fits m d) (hp : 0 < h) (hh : period m ∣ h)
    (hm : 30 < m) (ha : 10*a m+10 < m) (hb : m ≤ 100*a m+10) :
    ∃ V j w : ℕ, (m-10)*V+1=10^h ∧ 1 ≤ j ∧ j ≤ h ∧
      0 < w ∧ 10*w ≤ 10^j ∧ 10^j < 100*w ∧
      w+V%10^j=10^j ∧ a m+10^(h-j)=(V/10^j+1)*(m-10) ∧ (m-10)*w=a m*10^j+1 ∧
      j ≤ (Nat.digits 10 V).length ∧ j+(Nat.digits 10 (m-10)).length ≤ h+1 := by
  have hf := order_iff.mp hh
  have hh' := short hd (dvd_refl _) hf
  obtain ⟨V,hV⟩ := hf
  have hv : (m-10)*V+1=10^h := by
    rw [← hV,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  have hj : d%h+1 ≤ h := Nat.mod_lt _ hp
  obtain ⟨w,hw⟩ := complement (A:=a m) (by omega) (by omega) (by omega)
    (by omega) hj hv hh'
  exact ⟨V,d%h+1,w,hv,by omega,hj,hw⟩

theorem period_seven : period 2401 = 199 := by
  have hs : period 2401 ∣ 199 := order_iff.mpr (by decide +kernel)
  rcases (Nat.dvd_prime (by decide +kernel : Nat.Prime 199)).mp hs with h|h
  · have hh := order_iff.mp (show period 2401 ∣ 1 by rw [h])
    exact (by decide : ¬(2401-10 ∣ 10^1-1)) hh |>.elim
  exact h

end DecimalFixedPoint.Progression
