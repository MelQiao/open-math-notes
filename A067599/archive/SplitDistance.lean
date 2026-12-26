import SplitParity

/-! # An effective inequality for the distance to a distinct square -/

namespace DecimalFixedPoint.Affine

variable {M T c X w d i : ℕ}

theorem Near.distance (h : Near M T c) :
    ∃ X d : ℕ, 0 < d ∧ 3*d*T^3 < M^6 ∧
      (X^2+d=40000*c*T ∨ 40000*c*T+d=X^2) := by
  obtain ⟨X,y,v,k,hy,hs,hv,hk,he,hne⟩ := h
  have h₁ : 400*k*v^2 ≤ 40000*y^3 := by
    have hv' := hv.trans (Nat.le_self_pow (by decide : 3 ≠ 0) y)
    exact Nat.mul_le_mul (by omega) hv'
  have h₂ : y^2*v^2 ≤ 40000*y^3 := by
    nlinarith only [Nat.mul_le_mul_left (y^2) hv,Nat.zero_le (y^3)]
  have hbound (d : ℕ) (hd : d ≤ 40000*y^3) : 3*d*T^3 < M^6 := by
    have hp := Nat.pow_lt_pow_left hs (by decide : 3 ≠ 0)
    nlinarith only [hp,Nat.mul_le_mul_right (T^3) hd,Nat.zero_le (T^3*y^3)]
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨X,40000*c*T-X^2,by omega,hbound _ (by omega),.inl (by omega)⟩
  exact ⟨X,X^2-40000*c*T,by omega,hbound _ (by omega),.inr (by omega)⟩

private theorem distinct_squares (hd : 0 < d)
    (he : X^2+d=w^2 ∨ w^2+d=X^2) : w ≤ d := by
  rcases he with h|h
  · have : X < w := by
      by_contra! hx
      have := Nat.pow_le_pow_left hx 2
      omega
    nlinarith
  have : w < X := by
    by_contra! hx
    have := Nat.pow_le_pow_left hx 2
    omega
  nlinarith

theorem Near.exact_gap (hc : 0 < c) (h : Near M T c) (hw : c*T=w^2) :
    (10*T^2)^7 < M^24 := by
  obtain ⟨X,d,hd,hb,he⟩ := h.distance
  have hs : 40000*c*T=(200*w)^2 := by rw [mul_assoc,hw]; ring
  rw [hs] at he
  have hx := distinct_squares hd he
  have ht : T ≤ w^2 := by rw [← hw]; exact Nat.le_mul_of_pos_left _ hc
  have h₁ : 600*w*T^3 < M^6 := by
    nlinarith only [hb,Nat.mul_le_mul_right (T^3) hx]
  calc
    _ ≤ (600*w*T^3)^4 := by
      have h₂ := Nat.pow_le_pow_left ht 2
      nlinarith only [Nat.mul_le_mul_right (10^7*T^12) h₂, Nat.zero_le (w^4*T^12)]
    _ < (M^6)^4 := Nat.pow_lt_pow_left h₁ (by decide)
    _ = M^24 := by ring

theorem Near.not_square (hc : 0 < c) (h : Near M (10^(i/2)) c) (ht : M^24 ≤ 10^(7*i)) :
    ∀ w : ℕ, c*10^(i/2) ≠ w^2 := by
  intro w hw
  apply not_le_of_gt (h.exact_gap hc hw)
  apply ht.trans
  rw [← pow_mul,← pow_succ',← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end DecimalFixedPoint.Affine
