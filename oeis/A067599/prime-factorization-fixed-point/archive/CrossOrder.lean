import Diamond

/-! # A common divisor of two short decimal expressions -/

namespace DecimalFixedPoint.Diamond

variable {A C D E f r s a b w t z H P Q X Y : ℕ}

private theorem lift (hd : f ∣ P+1) (he : f ∣ Q+1)
    (hx : 0 < X) (hb : X+Y < f) (h : P^r*X=Q^s*Y) : X=Y := by
  have sign {v : ℕ} (hv : f ∣ v+1) : (v : ZMod f) = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hv
    rw [Nat.cast_add,Nat.cast_one] at this
    exact eq_neg_iff_add_eq_zero.mpr this
  have hz := congrArg (fun x : ℕ => (x : ZMod f)) h
  simp only [Nat.cast_mul,Nat.cast_pow,sign hd,sign he] at hz
  have hne : (X : ZMod f)+(Y : ZMod f) ≠ 0 := by
    rw [← Nat.cast_add,ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun hd' => (Nat.le_of_dvd (by omega) hd').not_gt hb
  apply Nat.ModEq.eq_of_lt_of_lt _ ((Nat.le_add_right _ _).trans_lt hb)
    ((Nat.le_add_left _ _).trans_lt hb)
  rw [← ZMod.natCast_eq_natCast_iff]
  rcases neg_one_pow_eq_or (ZMod f) r with h₁|h₁ <;>
    rcases neg_one_pow_eq_or (ZMod f) s with h₂|h₂ <;>
    simp only [h₁,h₂,one_mul,neg_mul] at hz
  · exact hz
  · exact (hne (eq_neg_iff_add_eq_zero.mp hz)).elim
  · exact (hne (neg_eq_iff_add_eq_zero.mp hz)).elim
  · exact neg_injective hz

private theorem reduce (ha : 0 < A) (hc : 0 < C)
    (hd : f ∣ A*10^D+1) (he : f ∣ C*10^E+1)
    (hx : D*r+a=E*s+b) (hy : C^s*10^a + A^r*10^b < f) :
    (A*10^D)^r=(C*10^E)^s := by
  have h₀ : (A*10^D)^r*(C^s*10^a) = (C*10^E)^s*(A^r*10^b) := by
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
    calc
      _ = A^r*C^s*10^(D*r+a) := by rw [pow_add];ring
      _ = _ := by rw [hx,pow_add];ring
  have hv := lift hd he (by positivity) hy h₀
  rw [hv] at h₀
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h₀

/-- Unless the two positive numbers are multiplicatively dependent,
a common factor cannot be too large. -/
theorem cross (ha : 0 < A) (hc : 0 < C)
    (ha' : A ≤ 10^w) (hc' : C ≤ 10^w)
    (hd : f ∣ A*10^D+1) (he : f ∣ C*10^E+1)
    (hle : D ≤ E) (he₁ : 2*(w*t+z) ≤ E) (he₂ : E < t*(2*(w*t)+4*z))
    (hf : 2*10^(2*(w*t+z)-1) < f) :
    ∃ r s, 0 < r ∧ s ≤ r ∧ (A*10^D)^r=(C*10^E)^s := by
  obtain ⟨r,s,a,b,hr,hs,heq,h₁,h₂⟩ := relation hle he₁ he₂
  refine ⟨r,s,hr,hs,reduce ha hc hd he heq (lt_of_le_of_lt ?_ hf)⟩
  rw [two_mul]
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc' s)).trans
    rw [← pow_mul,← pow_add]
    have := Nat.mul_le_mul_left w hs
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha' r)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end DecimalFixedPoint.Diamond
