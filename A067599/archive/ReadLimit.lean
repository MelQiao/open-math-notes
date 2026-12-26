import ReadFinal

/-! # A fixed point hidden inside a composite candidate must have only short prime factors -/

namespace DecimalFixedPoint.ReadBack

open OeisA67599 Progression

variable {m n p A B D Q Y S k w l : ℕ}

private theorem high (hm : m = B+10) (he : B*Q = A*10^D+1) (hd : 2 ≤ D)
    (hu : Q < 10^(D-1)) (ha : A < 10^l) : m*Q < 10^(D+l) := by
  have h₁ := Nat.mul_le_mul_right (10^D) (show A+1 ≤ 10^l by omega)
  rw [add_mul,one_mul,mul_comm (10^l),←pow_add] at h₁
  have h₂ : 10*Q+10 ≤ 10^D := by
    have hv := Nat.mul_le_mul_left 10 (show Q+1 ≤ 10^(D-1) by omega)
    rw [Nat.mul_succ,←pow_succ',show D-1+1 = D by omega] at hv
    exact hv
  rw [hm,add_mul,he]
  omega

/-- The primitive-power hypothesis concerns the numerator with the unit removed.
The result does not require m to be the product of the first blocks of the real factorization. -/
theorem hidden (hm : m = B+10) (hb : 10 < B) (hw : B*10^l ≤ 10^w)
    (ha : 0 < A) (ha' : A < 10^l) (hd : 2 ≤ D)
    (he : B*Q = A*10^D+1) (hu : Q < 10^(D-1)) (hq : ¬Q.Prime)
    (hpow : ∀ v t : ℕ, A*10^D = v^t → t ≤ 1)
    (hn : a (m*Q) = m*Q) (hp : p ∈ (m*Q).primeFactors) (hbig : m < p) :
    let k := (Nat.digits 10 p).length
    k*k ≤ (2*l+w+2)*k+2*w*D := by
  let k := (Nat.digits 10 p).length
  have hp' := Nat.mem_primeFactors.mp hp
  have hQ : p ∣ Q := (hp'.1.dvd_mul.mp hp'.2.1).resolve_left fun h =>
    hbig.not_ge (Nat.le_of_dvd (by omega) h)
  have hq₀ : 0 < Q := by
    by_contra! hh
    rw [show Q = 0 by omega,mul_zero] at he
    omega
  have hne : p ≠ Q := by rintro rfl;exact hq hp'.1
  have hp₀ : 0 < p := by omega
  have hkp : 0 < k :=
    (Nat.lt_digits_length_iff (b:=10) (by decide) p).mpr (by rw [pow_zero];omega)
  have h₁ : 10^(k-1) ≤ p := (Nat.lt_digits_length_iff (b:=10) (by decide) p).mp
    (by change k-1 < k;omega)
  have h₂ : p < 10^k := lt_shift p
  have h₃ : k < D := by
    have ht := h₁.trans_lt ((Nat.le_of_dvd hq₀ hQ).trans_lt hu)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp ht
    omega
  have hn₀ : 2 ≤ m*Q := (show 2 ≤ m by omega).trans (Nat.le_mul_of_pos_right _ hq₀)
  obtain ⟨Y,x,S,hx,hs,hh⟩ := prime_before hn₀ hp
  rw [hn] at hh
  change m*Q = (Y*10^k+p)*10^x+S at hh
  change k*k ≤ (2*l+w+2)*k+2*w*D
  by_cases hx₁ : x = 1
  · subst x
    rw [pow_one] at hs hh
    have hw₁ := (Nat.le_mul_of_pos_right B (by positivity : 0 < 10^l)).trans hw
    have ha₁ := ha'.le.trans ((Nat.le_mul_of_pos_left (10^l) (by omega : 0 < B)).trans hw)
    have ht := terminal hm hb hw₁ hh hs he (by omega) h₂ h₃ h₁ hQ hne ha ha₁ hpow
    have h₄ : 1 ≤ D/k := (Nat.le_div_iff_mul_le hkp).mpr (by omega)
    have h₅ := Nat.le_mul_of_pos_right w h₄
    have h₆ : 0 < l := by
      by_contra! h
      rw [show l = 0 by omega,pow_zero] at ha'
      omega
    rw [Nat.mul_succ] at ht
    have hy := Nat.mul_le_mul_right k (show k ≤ 2*l+w+2+2*(w*(D/k)) by omega)
    refine hy.trans ?_
    rw [add_mul,show 2*(w*(D/k))*k = 2*w*(D/k*k) by ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self D k)) _
  have hs' := tail_size hm he hd hh (by omega)
  have hj : k+x ≤ D+l := by
    have hx' : 10^(k-1+x) < 10^(D+l) := by
      rw [pow_add]
      apply lt_of_le_of_lt _ (high hm he hd hu ha')
      rw [hh]
      exact (Nat.mul_le_mul_right _ (h₁.trans (Nat.le_add_left _ _))).trans (Nat.le_add_right _ _)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hx'
    omega
  obtain ⟨U,V,_,hU',hV₀,hV,h⟩ := interior hm hb hs' hs hh h₂ he hj hw
  exact length (G:=1) ha'.le ha (by omega) hU' hV₀ hV h₁ (by rw [←he];exact dvd_mul_of_dvd_right hQ _) h hkp

end DecimalFixedPoint.ReadBack

