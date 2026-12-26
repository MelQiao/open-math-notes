import AffinePaths

/-! # From disjoint supports at 2 and 5 to the seven geometric tests -/

namespace DecimalFixedPoint.Affine

variable {l m d C a b c e f g : ℕ}

/-- At most one of the three coordinates is divisible by a given prime. -/
structure Separate (a b c : ℕ) : Prop where
  ab : a = 0 ∨ b = 0
  ac : a = 0 ∨ c = 0
  bc : b = 0 ∨ c = 0

private theorem solo_of (hlm : l*m=10)
    (h : (d+1)*f=d*C+(d+1)*b) : Shape l m C d 1 (l^b*m^f) 1 := by
  have hh : d+1 ∣ d*C :=
    (Nat.dvd_add_iff_left (dvd_mul_right (d+1) b)).mpr (h ▸ dvd_mul_right (d+1) f)
  have hd : d+1 ∣ C := by
    apply (Nat.dvd_add_iff_right hh).mpr
    rw [← Nat.succ_mul]
    exact dvd_mul_right _ _
  have hf : f=d*(C/(d+1))+b := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < d+1)
    rw [h,mul_add,mul_left_comm (d+1) d,Nat.mul_div_cancel' hd]
  apply Shape.mid
  refine ⟨hd,b,?_⟩
  rw [hf,pow_add,← hlm,mul_pow]
  ring

private theorem ends (hlm : l*m=10) (hd : 1 ≤ d)
    (hac : a=0 ∨ c=0) (heg : e=0 ∨ g=0)
    (h : d*a+c=d*e+g+d*C) :
    Shape l m C d (l^a*m^e) 1 (l^c*m^g) := by
  rcases hac with rfl|rfl <;> rcases heg with rfl|rfl
  · simp only [mul_zero,zero_add] at h
    rw [h,pow_zero,one_mul,add_comm g,pow_add]
    have ht := Shape.high (l:=l) (m:=m) (C:=C) (d:=d) g
    rwa [← hlm,mul_pow,← mul_assoc] at ht
  · simp only [mul_zero,zero_add,add_zero] at h
    rw [pow_zero,one_mul,pow_zero,mul_one,h,← mul_add,add_comm e C]
    exact Shape.down e
  · simp only [mul_zero,zero_add,add_zero] at h
    have hc : C ≤ a := by
      by_contra! h'
      have := Nat.mul_lt_mul_of_pos_left h' hd
      omega
    have hg : g=d*(a-C) := by rw [Nat.mul_sub];omega
    rw [pow_zero,mul_one,pow_zero,one_mul,hg]
    have ht := Shape.up (l:=l) (m:=m) (C:=C) (d:=d) (a-C)
    rwa [Nat.add_sub_of_le hc] at ht
  · simp only [add_zero] at h
    rw [add_comm (d*e),← mul_add] at h
    have ha := Nat.eq_of_mul_eq_mul_left hd h
    rw [pow_zero,one_mul,ha,pow_add]
    have ht := Shape.low (l:=l) (m:=m) (C:=C) (d:=d) e
    rwa [← hlm,mul_pow,← mul_assoc] at ht

private theorem with_mid (hlm : l*m=10) (hd : 1 ≤ d) (hf : 1 ≤ f)
    (hac : a=0 ∨ c=0) (h : d*a+c+(d+1)*f=d*C) :
    Shape l m C d (l^a) (m^f) (l^c) := by
  by_cases hc : c=0
  · subst c
    rw [pow_zero]
    by_cases ha : a=0
    · subst a
      simp only [mul_zero,add_zero,zero_add] at h
      rw [pow_zero]
      simpa only [pow_zero,one_mul] using
        (solo_of hlm (b:=0) (f:=f) (d:=d) (C:=C) (by simpa only [mul_zero,add_zero] using h))
    rw [add_zero] at h
    have ht : (d+1)*f < d*C := by have := Nat.mul_pos hd (Nat.pos_of_ne_zero ha);omega
    have hdiv : d ∣ (d+1)*f := (Nat.dvd_add_iff_right (dvd_mul_right d a)).mpr
      (h.symm ▸ dvd_mul_right d C)
    have hdf : d ∣ f := by
      rw [Nat.succ_mul] at hdiv
      exact (Nat.dvd_add_iff_right (dvd_mul_right d f)).mpr hdiv
    have hau : a=C-(d+1)*f/d := by
      apply Nat.eq_of_mul_eq_mul_left hd
      rw [Nat.mul_sub,Nat.mul_div_cancel' hdiv]
      omega
    rw [hau]
    exact Shape.left f hf ht hdf
  have ha := hac.resolve_right hc
  subst a
  simp only [mul_zero,zero_add] at h
  rw [pow_zero,show c=d*C-(d+1)*f by omega]
  exact Shape.right f hf (by omega)

theorem shape_of (hlm : l*m=10) (hd : 1 ≤ d)
    (h₁ : Separate a b c) (h₂ : Separate e f g)
    (h : d*a+c+(d+1)*f=d*e+g+d*C+(d+1)*b) :
    Shape l m C d (l^a*m^e) (l^b*m^f) (l^c*m^g) := by
  have hab := h₁.ab
  have hbc := h₁.bc
  have hef := h₂.ab
  have hfg := h₂.bc
  by_cases hb : b=0
  · subst b
    simp only [mul_zero,add_zero] at h
    rw [pow_zero,one_mul]
    by_cases hf : f=0
    · subst f
      rw [pow_zero]
      exact ends hlm hd h₁.ac h₂.ac (by simpa only [mul_zero,add_zero] using h)
    have he : e=0 := by omega
    have hg : g=0 := by omega
    subst e g
    simp only [mul_zero,zero_add] at h
    rw [pow_zero,mul_one,mul_one]
    exact with_mid hlm hd (by omega) h₁.ac h
  have ha : a=0 := by omega
  have hc : c=0 := by omega
  subst a c
  simp only [mul_zero,zero_add] at h
  have hf : 0 < f := by
    by_contra! ht
    rw [show f=0 by omega,mul_zero] at h
    have := Nat.mul_pos (by omega : 0 < d+1) (Nat.pos_of_ne_zero hb)
    omega
  have he : e=0 := by omega
  have hg : g=0 := by omega
  subst e g
  simp only [mul_zero,zero_add] at h
  rw [pow_zero,one_mul,pow_zero]
  exact solo_of hlm h

end DecimalFixedPoint.Affine
