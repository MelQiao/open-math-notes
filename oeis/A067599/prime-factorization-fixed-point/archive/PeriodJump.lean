import CutPosition

/-! # Consecutive singleton primes and the obstruction from one large block -/

namespace DecimalFixedPoint.Progression

variable {A B V a c p q k m x y X Y Z S S' j f t u h : ℕ}

/-- The same offset k is used throughout one side of the decimal cut. -/
theorem next_digit (hs : S=(X+q)*Y+S') (hz : Z=10*X*Y)
    (hc : c*Z=V*S+k) (ha : a*X*Y=V*q*Y+V*S'+k)
    (hx : 0<X) (hy : 0<Y) : 10*c=V+a := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hx hy)
  linear_combination hc - ha - c*hz + V*hs

theorem next_block (he : V*p+c=a*X) (hc : 10*c=V+B) :
    a*(10*X)=V*(10*p+1)+B := by
  linear_combination hc - 10*he

/-- Two jumps of an increasing orbit of multiplication modulo V. -/
theorem two_jumps (h₁ : a*X=V*p+(a+x)) (h₂ : (a+x)*X=V*q+(a+x+y)) :
    a*y ≡ a*x+x^2 [MOD V] := by
  have he : a*y+V*(a*q)=a*x+x^2+V*((a+x)*p) := by
    linear_combination (a+x)*h₁ - a*h₂
  have h := congrArg (· % V) he
  simpa [Nat.ModEq] using h

theorem equal_jumps (h₁ : a*X=V*p+(a+x)) (h₂ : (a+x)*X=V*q+(a+x+x)) :
    V ∣ x^2 := by
  have h := two_jumps h₁ h₂
  exact Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_left_cancel' (a*x) (by simpa using h.symm : a*x+x^2 ≡ a*x+0 [MOD V]))

theorem two_terms (ha : 0<A) (hd : 10^h ∣ A+B*10^t) : 10^h ≤ A*(B+1) := by
  rcases le_total h t with h₀ | h₀
  · have hh : 10^h∣A := (Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_right (pow_dvd_pow 10 h₀) B)).mpr hd
    exact (Nat.le_of_dvd ha hh).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hh : 10^t∣A := (Nat.dvd_add_iff_left (dvd_mul_left (10^t) B)).mpr
    (dvd_trans (pow_dvd_pow 10 h₀) hd)
  have := Nat.mul_le_mul_left B (Nat.le_of_dvd ha hh)
  have := Nat.le_of_dvd (by omega) hd
  rw [mul_add,mul_one,mul_comm A]
  omega

theorem one_large (hm : m*p=u*f+10) (hv : f*V+1=10^h)
    (hk : (A*10^j+p)*10+1+10^t=k*f) :
    10^(min h j) ≤ (100*V+m*V+(m*k-10*u))*(m*V+1) := by
  have hm₀ : 0 < m := by
    by_contra! h'
    rw [show m=0 by omega,zero_mul] at hm
    omega
  have hx : 10*u < m*k := by
    apply Nat.lt_of_mul_lt_mul_right (a:=f)
    have he : 10*p<k*f := by
      rw [← hk]
      nlinarith only [Nat.zero_le (A*10^j),Nat.zero_le (10^t)]
    have hh := Nat.mul_lt_mul_of_pos_left he hm₀
    rw [mul_assoc,mul_assoc]
    rw [mul_left_comm] at hh
    omega
  have he : 100*V+m*V+(m*k-10*u)+m*V*10^t+10*m*V*A*10^j=(m*k-10*u)*10^h := by
    have hd := Nat.sub_add_cancel hx.le
    linear_combination (m*k-10*u)*hv + m*V*hk - 10*V*hm - f*V*hd
  apply two_terms (by omega) (t:=t)
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right
    (pow_dvd_pow 10 (min_le_right h j)) (10*m*V*A))).mpr
  rw [he]
  exact dvd_mul_of_dvd_right (pow_dvd_pow 10 (min_le_left h j)) _

end DecimalFixedPoint.Progression
