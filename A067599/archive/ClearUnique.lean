import ClearPrimitive

/-! # Two such large primes cannot be read in a negative-offset binomial -/

namespace DecimalFixedPoint.Clear

variable {p q F T V W x y u v i j H G : ℕ}

private theorem compare (hx : x.Coprime y) (hu : u.Coprime v) (he : x*v = u*y)
    : x = u ∧ y = v := by
  have h₁ : x ∣ u := hx.dvd_of_dvd_mul_right (by rw [←he]; exact dvd_mul_right _ _)
  have h₂ : u ∣ x := hu.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_right _ _)
  have h₃ : y ∣ v := hx.symm.dvd_of_dvd_mul_left (by rw [he];exact dvd_mul_left _ _)
  have h₄ : v ∣ y := hu.symm.dvd_of_dvd_mul_left (by rw [←he];exact dvd_mul_left _ _)
  exact ⟨Nat.dvd_antisymm h₁ h₂,Nat.dvd_antisymm h₃ h₄⟩

private theorem same (h : Base p F T V x y) (h' : Base q F T W x y)
    (hf : 0 < F) : p = q := by
  obtain ⟨a,_,ha,h₁⟩ := h.form
  obtain ⟨b,_,hb,h₂⟩ := h'.form
  have he : (F*p+V)*W = (F*q+W)*V := by rw [h₁,h₂,ha,hb];ring
  have hr : p*W = q*V := by
    apply Nat.eq_of_mul_eq_mul_left hf
    rw [add_mul,add_mul,mul_comm W V,mul_assoc F,mul_assoc F q] at he
    exact Nat.add_right_cancel he
  have hd : p ∣ q*V := by rw [←hr];exact dvd_mul_right _ _
  have hx : p ∣ q := (h.hp.dvd_mul.mp hd).resolve_right
    fun hv => h.hvp.not_ge (Nat.le_of_dvd h.hv hv)
  exact (Nat.prime_dvd_prime_iff_eq h.hp h'.hp).mp hx

theorem unique (h : Base p F T V x y) (h' : Base q F T W u v) (hf : 0 < F)
    (hi : 0 < i) (hi' : i ≤ T) (hj : 0 < j) (hj' : j ≤ T) (hg : 0 < G)
    (hp : H*y^i = G*x^i) (hq : H*v^j = G*u^j) : p = q := by
  have he : x^i*v^j = u^j*y^i := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [←mul_assoc,←hp,←mul_assoc,←hq]
    ring
  obtain ⟨h₁,h₂⟩ := compare (h.cop.pow i i) (h'.cop.pow j j) he
  obtain ⟨a,hx,hu⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hi.ne') h₁
  obtain ⟨b,hy,hv⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hi.ne') h₂
  have h₃ : j/i.gcd j = 1 :=
    h.exponent (Nat.div_pos (Nat.le_of_dvd hj (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_left _ hi)) ((Nat.div_le_self _ _).trans hj') hx hy
  have h₄ : i/i.gcd j = 1 :=
    h'.exponent (Nat.div_pos (Nat.le_of_dvd hi (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hi)) ((Nat.div_le_self _ _).trans hi') hu hv
  rw [h₃,pow_one] at hx hy
  rw [h₄,pow_one] at hu hv
  rw [hx,hy] at h
  rw [hu,hv] at h'
  exact same h h' hf

end DecimalFixedPoint.Clear
