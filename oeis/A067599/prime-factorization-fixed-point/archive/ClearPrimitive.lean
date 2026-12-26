import ReadBlock

/-! # Primitive rational bases coming from sufficiently large prime factors -/

namespace DecimalFixedPoint.Clear

variable {p q F x y z j T V : ℕ}

private theorem two_large (hp : p.Prime) (hx : F < x) (hy : F < y)
    (he : F*p = x*y) : False := by
  have hd : p ∣ x*y := by rw [←he];exact dvd_mul_left _ _
  have h₀ := hp.pos
  rcases hp.dvd_mul.mp hd with h|h
  · have h₁ := Nat.le_of_dvd (by omega : 0 < x) h
    have h₂ := Nat.mul_le_mul_right y h₁
    have h₃ := Nat.mul_lt_mul_of_pos_left hy h₀
    rw [mul_comm F] at he
    omega
  · have h₁ := Nat.le_of_dvd (by omega : 0 < y) h
    have h₂ := Nat.mul_le_mul_left x h₁
    have h₃ := Nat.mul_lt_mul_of_pos_right hx h₀
    omega

private theorem factor_gap (hj : 2 ≤ j) (h : F+y < x) :
    ∃ z, x^j-y^j = (x-y)*z ∧ F < z := by
  obtain ⟨z,hz⟩ := Nat.sub_dvd_pow_sub_pow x y j
  refine ⟨z,hz,?_⟩
  suffices x ≤ z by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x-y by omega)
  rw [←hz]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hi := Nat.pow_le_pow_right (by omega : 0 < x) (show 1 ≤ d by omega)
  rw [pow_one] at hi
  have h₁ := Nat.mul_le_mul_left (x-y) hi
  have h₂ := Nat.mul_le_mul_right y (Nat.pow_le_pow_left (show y ≤ x by omega) d)
  apply h₁.trans
  rw [pow_succ,pow_succ,Nat.sub_mul,mul_comm x (x^d),mul_comm y (x^d)]
  omega

theorem primitive (hp : p.Prime) (hj : 0 < j) (hy : 0 < y) (hz : 0 < z)
    (h : (F+1)^j*y^j < x^j) (he : F*p+y^j*z = x^j*z) : j = 1 := by
  by_contra! hj'
  rw [←mul_pow] at h
  have hh := (Nat.pow_lt_pow_iff_left hj.ne').mp h
  have hu := Nat.le_mul_of_pos_right F hy
  rw [add_mul,one_mul] at hh
  obtain ⟨w,hw,hw'⟩ := factor_gap (by omega : 2 ≤ j) (by omega : F+y < x)
  apply two_large hp (by omega : F < x-y) (hw'.trans_le (Nat.le_mul_of_pos_right w hz))
  rw [←mul_assoc,←hw,Nat.sub_mul,←he,Nat.add_sub_cancel]

/-- The input identity describes (F*p+V)/V in lowest terms as x/y. -/
structure Base (p F T V x y : ℕ) : Prop where
  hp : p.Prime
  hv : 0 < V
  hvp : V < p
  hy : 0 < y
  cop : x.Coprime y
  large : (F+1)^T*y < x
  form : ∃ z, 0 < z ∧ V = y*z ∧ F*p+V = x*z

theorem reduced (hp : p.Prime) (hv : 0 < V) (hvp : V < p) (h : (F+1)^T*V < F*p+V) :
    ∃ x y, Base p F T V x y := by
  obtain ⟨x,y,hc,hx,hy⟩ := Nat.exists_coprime (F*p+V) V
  set z := (F*p+V).gcd V
  have hz : 0 < z := Nat.gcd_pos_of_pos_right _ hv
  have hy' : 0 < y := by
    by_contra! he
    rw [show y = 0 by omega,zero_mul] at hy
    omega
  refine ⟨x,y,hp,hv,hvp,hy',hc,?_,z,hz,hy,hx⟩
  by_contra! ht
  have hh := Nat.mul_le_mul_right z ht
  rw [←hx,mul_assoc,←hy] at hh
  exact h.not_ge hh

theorem Base.exponent (h : Base p F T V x y) (hj : 0 < j) (hT : j ≤ T) {a b : ℕ}
    (hx : x = a^j) (hy : y = b^j) : j = 1 := by
  obtain ⟨z,hz,hv,he⟩ := h.form
  have hb := h.hy
  have h₁ := h.large
  rw [hy] at hb
  rw [hy,hx] at h₁
  rw [hv,hy,hx] at he
  have hb' : 0 < b := by
    by_contra! hn
    rw [show b = 0 by omega,zero_pow hj.ne'] at hb
    omega
  exact primitive h.hp hj hb' hz
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < F+1) hT)).trans_lt h₁) he

end DecimalFixedPoint.Clear
