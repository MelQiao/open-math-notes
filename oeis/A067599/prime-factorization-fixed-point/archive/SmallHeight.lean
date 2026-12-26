import CutPosition

/-! # A width bound from two decimal congruences of opposite signs -/

namespace DecimalFixedPoint.Opposite

variable {p A P S t x i j B K D V k a c s g l : ℕ}

theorem rounded (t : ℕ) (hj : 0<j) (hjt : j≤t) :
    ∃ s : ℕ, 0<s ∧ 2*s*j≤2*t+j ∧ 2*t≤2*s*j+j := by
  let s := (2*t+j)/(2*j)
  have h : (2*t+j)%(2*j)+2*s*j=2*t+j := by
    rw [mul_right_comm]
    exact Nat.mod_add_div _ _
  have hm := Nat.mod_lt (2*t+j) (show 0<2*j by omega)
  refine ⟨s,?_,by omega,by omega⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,mul_zero,zero_mul] at h
  omega

theorem divides (hd : p ∣ K*10^t+D) (he : p ∣ a*10^j-c) (ha : c≤a*10^j)
    (s : ℕ) : p ∣ K*c^s*10^(t-s*j)+D*a^s*10^(s*j-t) := by
  have h : c^s ≡ a^s*10^(s*j) [MOD p] := by
    rw [mul_comm s j,pow_mul,← mul_pow]
    exact ((Nat.modEq_iff_dvd' ha).mpr he).pow _
  have h₁ := (h.mul_left K).mul_right (10^(t-s*j))
  apply Nat.modEq_zero_iff_dvd.mp
  apply (h₁.add_right (D*a^s*10^(s*j-t))).trans
  apply Nat.modEq_zero_iff_dvd.mpr
  rw [mul_left_comm K,mul_assoc,mul_assoc K,← pow_add,show s*j+(t-s*j)=t+(s*j-t) by omega,
    pow_add]
  suffices h : a^s*(K*(10^t*10^(s*j-t)))+D*a^s*10^(s*j-t)=a^s*((K*10^t+D)*10^(s*j-t)) by
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
  ring

theorem width (hd : p ∣ K*10^t+D) (he : V*p+c=a*10^j)
    (hk : 0<K) (hkd : K+D≤10^l) (hc : 0<c)
    (ha : a≤10^g) (hc' : c≤10^g) (s : ℕ) :
    (Nat.digits 10 p).length ≤ l+g*s+max (t-s*j) (s*j-t)+1 := by
  have hh : p ∣ a*10^j-c := by rw [← he,Nat.add_sub_cancel]; exact dvd_mul_left _ _
  have hz : c ≤ a*10^j := by omega
  have h := Nat.le_of_dvd (by positivity) (divides hd hh hz s)
  set e := max (t-s*j) (s*j-t)
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hc' s))
    (Nat.pow_le_pow_right (by decide : 0<10) (le_max_left (t-s*j) (s*j-t)))
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_left D (Nat.pow_le_pow_left ha s))
    (Nat.pow_le_pow_right (by decide : 0<10) (le_max_right (t-s*j) (s*j-t)))
  apply (Nat.digits_length_le_iff (b:=10) (by decide) p).mpr
  have h₃ := h.trans (Nat.add_le_add h₁ h₂)
  rw [← add_mul,← add_mul,← pow_mul] at h₃
  rw [pow_succ,pow_add,pow_add]
  exact lt_of_le_of_lt (h₃.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkd)))
    (by exact lt_mul_of_one_lt_right (by positivity) (by decide))

theorem height (hd : p ∣ K*10^t+D) (he : V*p+c=a*10^j)
    (hk : 0<K) (hkd : K+D≤10^l) (hc : 0<c)
    (ha : a≤10^g) (hc' : c≤10^g)
    (hpl : l+j ≤ (Nat.digits 10 p).length) (hj : 0<j) (hjt : j≤t) :
    j^2 ≤ 2*g*t+(g+2)*j := by
  obtain ⟨s,_,h₁,h₂⟩ := rounded t hj hjt
  have hw := hpl.trans (width hd he hk hkd hc ha hc' s)
  have hx : 2*max (t-s*j) (s*j-t) ≤ j := by
    rw [mul_assoc] at h₁ h₂
    omega
  have hy : j ≤ 2*(g*s)+2 := by omega
  nlinarith only [Nat.mul_le_mul_right j hy,Nat.mul_le_mul_left g h₁]

end DecimalFixedPoint.Opposite
