import BinomialDigits

/-! # A divisor read inside the digits of a decimal binomial with nonnegative constant -/

namespace DecimalFixedPoint.ReadBack

variable {A G U V k p D j r t l w : ℕ}

/-- The opposite signs imply that the small multiple is strictly positive. -/
theorem multiple (hd : p ∣ A*10^D+G) (hk : U*10^k ≡ V [MOD p])
    (he : D+t=k*j+r) :
    p ∣ A*V^j*10^r+G*U^j*10^t := by
  have h : p ∣ (A*10^D+G)*(U^j*10^t) := dvd_mul_of_dvd_left hd _
  have h₁ : (A*10^D+G)*(U^j*10^t) = A*(U*10^k)^j*10^r+G*U^j*10^t := by
    rw [add_mul]
    congr 1
    calc
      _ = A*U^j*10^(D+t) := by rw [pow_add];ring
      _ = _ := by rw [he,pow_add,mul_pow,←pow_mul];ring
    ring
  rw [h₁] at h
  have h₂ := (((hk.pow j).mul_left A).mul_right (10^r)).add_right (G*U^j*10^t)
  exact (Nat.dvd_iff_mod_eq_zero).mpr (Eq.trans (Eq.symm h₂) (Nat.dvd_iff_mod_eq_zero.mp h))

private theorem room (ha : A≤10^l) (hA : 0<A) (hg : G≤10^l)
    (hu' : U≤10^w) (hV : 0<V) (hv : V≤10^w)
    (hp : 10^(k-1)≤p) (hd : p ∣ A*10^D+G) (hk : U*10^k ≡ V [MOD p])
    (he : D+t=k*j+r) : k≤l+w*j+max r t+1 := by
  have h := multiple hd hk he
  have m := Nat.le_of_dvd (by positivity) h
  have h₁ : A*V^j*10^r ≤ 10^(l+w*j+max r t) := by
    rw [pow_add,pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul ha (Nat.pow_le_pow_left hv _))
      (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have h₂ : G*U^j*10^t ≤ 10^(l+w*j+max r t) := by
    rw [pow_add,pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul hg (Nat.pow_le_pow_left hu' _))
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  by_contra! hn
  have hs := Nat.pow_le_pow_right (by decide : 0<10)
    (show l+w*j+max r t+1≤k-1 by omega)
  rw [pow_succ] at hs
  have : 0 < 10^(l+w*j+max r t) := by positivity
  omega

/-- A sharp necessary inequality for the two nearest multiples of k. -/
theorem bounds (ha : A≤10^l) (hA : 0<A) (hg : G≤10^l)
    (hu' : U≤10^w) (hV : 0<V) (hv : V≤10^w)
    (hp : 10^(k-1)≤p) (hd : p ∣ A*10^D+G) (hk : U*10^k ≡ V [MOD p])
    (h₀ : 0<k) :
    k≤l+w*(D/k)+D%k+1 ∧ D%k≤l+w*(D/k+1)+1 := by
  have h := Nat.mod_add_div D k
  have ht := Nat.mod_lt D h₀
  have hr := room ha hA hg hu' hV hv hp hd hk
    (show D+0=k*(D/k)+D%k by omega)
  have hr' := room ha hA hg hu' hV hv hp hd hk
    (show D+(k-D%k)=k*(D/k+1)+0 by rw [Nat.mul_succ];omega)
  omega

theorem length (ha : A≤10^l) (hA : 0<A) (hg : G≤10^l)
    (hu' : U≤10^w) (hV : 0<V) (hv : V≤10^w)
    (hp : 10^(k-1)≤p) (hd : p ∣ A*10^D+G) (hk : U*10^k ≡ V [MOD p])
    (h₀ : 0<k) :
    k*k ≤ (2*l+w+2)*k+2*w*D := by
  obtain ⟨h,h'⟩ := bounds ha hA hg hu' hV hv hp hd hk h₀
  rw [Nat.mul_succ] at h'
  have h₁ := Nat.mul_le_mul_right k (show k≤2*l+w+2+2*(w*(D/k)) by omega)
  apply h₁.trans
  rw [add_mul,show 2*(w*(D/k))*k=2*w*(D/k*k) by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self D k)) _

end DecimalFixedPoint.ReadBack

