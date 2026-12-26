import SuffixDivisor

/-! # A line of three reciprocal prefixes forces a large common factor -/

namespace DecimalFixedPoint.Fiber

variable {M N P i j k B I : ℕ}

private theorem capture {t : ℕ} (hm : M ∣ N*t) : M ∣ M.gcd N*t := by
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (dvd_mul_right M t) hm

/-- j is the separation of the other two points, in units of the
common decimal modulus. M can only draw factors from their two gcds and j. -/
theorem line_div (h : N*P*j + M*N*k = M*P*i) :
    M ∣ M.gcd N * M.gcd P * j := by
  have h₁ : M ∣ N*P*j := by
    have ha : M ∣ N*P*j + M*N*k := by rw [h,mul_assoc];exact dvd_mul_right _ _
    exact (Nat.dvd_add_iff_left (by rw [mul_assoc];exact dvd_mul_right _ _)).mpr ha
  rw [mul_assoc] at h₁
  have h₂ := capture h₁
  rw [mul_left_comm] at h₂
  rw [mul_comm (M.gcd N),mul_assoc]
  exact capture h₂

theorem line_height (h : N*P*j + M*N*k = M*P*i) (hp : 0 < M) (hj : 0 < j) :
    M ≤ M.gcd N * M.gcd P * j :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left N hp)
    (Nat.gcd_pos_of_pos_left P hp)) hj) (line_div h)

theorem line_cube (h : N*P*j + M*N*k = M*P*i) (hp : 0 < M) (hj : 0 < j)
    (ha : M.gcd N ≤ I) (hb : M.gcd P ≤ I) (hc : j ≤ I) : M ≤ I^3 := by
  rw [pow_succ,sq]
  exact (line_height h hp hj).trans (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)

theorem large_pair (h : N*P*j + M*N*k = M*P*i) (hj : 0 < j)
    (hb : B*j < M) : B < (M.gcd N)^2 ∨ B < (M.gcd P)^2 := by
  have hd : B < M.gcd N * M.gcd P :=
    Nat.lt_of_mul_lt_mul_right (hb.trans_le (line_height h (by omega) hj))
  rw [sq,sq]
  rcases le_total (M.gcd N) (M.gcd P) with h₁ | h₁
  · exact Or.inr (hd.trans_le (Nat.mul_le_mul_right _ h₁))
  · exact Or.inl (hd.trans_le (Nat.mul_le_mul_left _ h₁))

/-- A fourth point cannot leave the line through the heavy pair. The
two sides X and Y of the new collinearity test are divisible by the gcd. -/
theorem extend_pair {D X Y : ℕ}
    (hp : D.Coprime M) (hD : X ≡ Y [MOD D])
    (hx : M.gcd N ∣ X) (hy : M.gcd N ∣ Y)
    (h₁ : X^2 ≤ D^2*B) (h₂ : Y^2 ≤ D^2*B)
    (hg : B < (M.gcd N)^2) : X = Y := by
  have he := (Nat.modEq_and_modEq_iff_modEq_mul
    (hp.of_dvd_right (Nat.gcd_dvd_left M N))).mp
    ⟨hD,(Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm⟩
  by_cases hz : D = 0
  · rw [hz] at hD
    simpa using hD
  have h₃ := Nat.mul_lt_mul_of_pos_left hg (pow_pos (Nat.pos_of_ne_zero hz) 2)
  apply he.eq_of_lt_of_lt
  · rw [← Nat.mul_self_lt_mul_self_iff,← sq,← sq,mul_pow]
    exact h₁.trans_lt h₃
  · rw [← Nat.mul_self_lt_mul_self_iff,← sq,← sq,mul_pow]
    exact h₂.trans_lt h₃

#print axioms line_div
#print axioms line_height
#print axioms line_cube
#print axioms large_pair
#print axioms extend_pair

end DecimalFixedPoint.Fiber
