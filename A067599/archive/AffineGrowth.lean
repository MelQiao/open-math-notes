import AffineBlocks

/-! # If the coefficients stay short, the final length grows at least quadratically -/

namespace DecimalFixedPoint.Affine

variable {M A r q ℓ a c k t d i j : ℕ} {b : ℤ}

theorem nearest (hk : 0 < k) (h : k ≤ t) :
    ∃ d i j : ℕ, 1 ≤ d ∧ j+t=i+k*d ∧ 2*max i j ≤ k ∧ 2*k*d ≤ 2*t+k := by
  let d := (2*t+k)/(2*k)
  have h₁ : 1 ≤ d := (Nat.le_div_iff_mul_le (by omega : 0<2*k)).mpr (by omega)
  have h₂ := Nat.div_add_mod (2*t+k) (2*k)
  have h₃ := Nat.mod_lt (2*t+k) (by omega : 0 < 2*k)
  change 2*k*d+_=_ at h₂
  rw [mul_assoc] at h₂
  refine ⟨d,t-k*d,k*d-t,h₁,by omega,?_,?_⟩
  · omega
  · rw [mul_assoc]
    omega

theorem growth (hf : Free M A) (hm : 110 ≤ M) (hm' : M < 10^10)
    (hA : 100*A+100 < M) (hr : 0 < r) (hrq : r ≤ q)
    (hb : M*r-10 ∣ M+10*shift q*(10*M*A*shift r+(M+100)))
    (h : (c:ℤ)*r=(a:ℤ)*shift r+b) (ha : 0<a)
    (ha' : a ≤ 10^ℓ) (hb' : b.natAbs ≤ 10^ℓ) (hc' : c ≤ 10^ℓ) :
    let k := (Nat.digits 10 r).length
    let t := (Nat.digits 10 q).length
    k*k ≤ 24*k+(11+ℓ)*(2*t+3*k) := by
  let k := (Nat.digits 10 r).length
  let t := (Nat.digits 10 q).length
  have hk : 0 < k := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) r).mpr hr
  obtain ⟨d,i,j,hd,he,hj,ht⟩ := nearest hk (Uniform.shift_mono hrq)
  change 2*k*d ≤ 2*t+k at ht
  have hq : 10^j*shift q=10^i*(shift r)^d := by
    unfold shift
    rw [← pow_mul,← pow_add,← pow_add,he]
  have h₀ := height hf hm hr hb hd hq h ha ha' hb' hc'
  have h₁ : 10^k ≤ 10^(12+max i j+(11+ℓ)*(d+1)) := by
    rw [pow_add,pow_add,pow_mul,pow_add 10 11]
    refine h₀.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ ?_) (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (show M+10 ≤ 10^11 by omega)) _))
    omega
  have h₂ : k ≤ 12+max i j+(11+ℓ)*(d+1) := by
    by_contra! hi
    exact (not_lt.mpr h₁) (Nat.pow_lt_pow_right (by decide) hi)
  have h₃ : k ≤ 24+(11+ℓ)*2*(d+1) := by
    rw [mul_right_comm (11+ℓ) 2]
    omega
  refine le_trans (Nat.mul_le_mul_right k h₃) ?_
  rw [add_mul,mul_assoc,mul_assoc,add_mul d,one_mul,mul_comm d k]
  have h₄ : 2*(k*d+k) ≤ 2*t+3*k := by rw [mul_assoc] at ht; omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h₄) _

end DecimalFixedPoint.Affine
