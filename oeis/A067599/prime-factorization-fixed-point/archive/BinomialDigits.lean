import BinomialFold

/-! # Effective isolation of a terminal prime from shorter decimal coefficients -/

namespace DecimalFixedPoint.PowerOrder

variable {A q D b c L N H K m : ℕ}

/-- Sufficient room for both rotations, even for two L-digit coefficients. -/
theorem room (hA : A^N ≤ 10^K) (hD : K+2*L+5≤D)
    (hq : 10^(D-2)≤q) (hc : c≤10^L) (hb : b≤10^L) :
    c*10^(D-L-3)+b*A^N*10^(L+2) < q := by
  have hx : c*10^(D-L-3) ≤ 10^(D-3) := by
    apply le_trans (Nat.mul_le_mul_right _ hc)
    rw [←pow_add, show L+(D-L-3)=D-3 by omega]
  have hy : b*A^N*10^(L+2) ≤ 10^(D-3) := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb hA))
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply lt_of_lt_of_le _ hq
  rw [show D-2=D-3+1 by omega,pow_succ 10 (D-3)]
  have : 0 < 10^(D-3) := by positivity
  omega

theorem short_sum (ha : 0<A) (hd : q ∣ A*10^D+1) (hA : A^N ≤ 10^K)
    (hD : K+2*L+5≤D) (hq : 10^(D-2)≤q)
    (hb : 0<b) (hb' : b≤10^L) (hc : 0<c) (hc' : c≤10^L)
    (hh : H<D*N) (hf : q ∣ c*10^H+b) :
    ∃ j : ℕ, j≤N ∧ Odd j ∧ c*10^H=b*(A*10^D)^j := by
  have ht : 2*b<q := by
    have h := Nat.pow_le_pow_right (by decide : 0<10) (show L+1≤D-2 by omega)
    rw [pow_succ] at h
    omega
  exact binomial_sum ha hd hb hc hh (by omega) (room hA hD hq hc' hb') ht hf

theorem effective (ha : 0<A) (hne : ∀ r : ℕ, A ≠ 10^r)
    (hd : q ∣ A*10^D+1) (hA : A^N ≤ 10^K) (hD : K+5≤D) (hq : 10^(D-2)≤q)
    (hh : 0<H) (hf : 10^H ≡ 1 [MOD q]) : D*N ≤ H := by
  have hs := room (b:=1) (c:=1) (L:=0) hA (by omega) hq (by decide) (by decide)
  simp only [one_mul] at hs
  exact binomial_period ha hne hd (by omega) hs hh hf

open OeisA67599 Progression

/-- Every fixed point ending in a new prime has the effective period bound. -/
theorem fixed_period (hm : 2 ≤ m) (hq : q.Prime)
    (hmax : ∀ p ∈ m.primeFactors, p<q) (he : a (m*q) = m*q)
    (hA : a m ^ N ≤ 10^K) (hD : K+5 ≤ (Nat.digits 10 q).length+1)
    (hh : 0<H) (hf : 10^H ≡ 1 [MOD q]) :
    ((Nat.digits 10 q).length+1)*N ≤ H := by
  let d := (Nat.digits 10 q).length
  have h : 10^(d+1-2) ≤ q :=
    (Nat.lt_digits_length_iff (b:=10) (by decide) q).mp (by change d+1-2<d;unfold d;omega)
  have hd := (last_prime_iff hm hq hmax).mp he
  unfold shift at hd
  rw [show ∀ w : ℕ, 10*a m*10^w=a m*10^(w+1) from fun w => by ring] at hd
  have ha : 0 < a m := by
    obtain ⟨u,e,hu,he',hv⟩ := Cubic.end_block hm
    omega
  exact effective ha (code_ne hm) (dvd_of_mul_left_eq _ hd) hA hD h hh hf

end DecimalFixedPoint.PowerOrder
