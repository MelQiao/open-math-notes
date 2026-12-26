import RepdigitCut

/-! # No nonempty prefix whose denominator is a decimal repdigit -/

namespace DecimalFixedPoint.Progression

open OeisA67599 Tiles

variable {m d h s : ℕ}

private theorem elevens (e : ℕ) : 11^e ≡ 10*e+1 [MOD 100] := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ]
    refine (ih.mul_right 11).trans ?_
    unfold Nat.ModEq
    omega

private theorem conflict (hm : 2 ≤ m) (hm' : m.primeFactors={11})
    (hs : s≤9) (he : m-10=s*(10*a m+1)) (ha : a m%10=1) : False := by
  have h₀ : 11 ∈ m.primeFactors := by rw [hm']; simp
  have hpow := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
  rw [hm',Finset.prod_singleton] at hpow
  symm at hpow
  let e := m.factorization 11
  have he' : 1≤e := exponent_pos hm h₀
  have hmax (p : ℕ) (hp : p ∈ m.primeFactors) : p < 13 := by
    rw [hm'] at hp
    exact (Finset.mem_singleton.mp hp).trans_lt (by decide)
  have hcode : a m=11*shift e+e := by
    have hv := encode_pair (by decide : Nat.Prime 11) (by decide : Nat.Prime 13)
      (by decide) he' (by decide : 1≤1)
    change 11^e=m at hpow
    rw [hpow,pow_one,append_prime hm (by decide) hmax] at hv
    change (a m*shift 13+13)*10+1=((11*shift e+e)*shift 13+13)*shift 1+1 at hv
    rw [shift_digit (by decide : 0<1) (by decide)] at hv
    apply Nat.eq_of_mul_eq_mul_right (shift_pos 13)
    omega
  have hd : 10 ∣ shift e := by
    have hl := (Nat.lt_digits_length_iff (b:=10) (k:=0) (by decide) e).mpr he'
    exact Nat.pow_dvd_pow 10 (show 1 ≤ (Nat.digits 10 e).length from hl)
  have hmod := elevens e
  change 11^e=m at hpow
  rw [hpow] at hmod
  unfold Nat.ModEq at hmod
  have hs' : s=1 := by
    rw [mul_add,mul_one,← mul_assoc,mul_comm s 10,mul_assoc] at he
    omega
  rw [hs',one_mul] at he
  omega

theorem no_repdigit (hd : fits m d) (hb : 10*a m < m-10) (hh : 0<h)
    (hs : s≤9) : m-10 ≠ s*series 1 h := by
  intro he
  have hm : 2 ≤ m := by omega
  obtain ⟨hF,hA⟩ := repdigit_cut hd hb hh hs he
  have h₀ := Balance.code_lower hm
  have h₁ : h≥2 := by
    by_contra! hlt
    rw [show h-1=0 by omega,pow_zero] at hA
    omega
  have ha : a m%10=1 := by
    have := Nat.pow_dvd_pow 10 (show 1 ≤ h-1 by omega)
    rw [pow_one,← hA] at this
    omega
  have hm9 : 9*m=s*10^h+(90-s) := by
    have hl : m=s*series 1 h+10 := by omega
    rw [← nines]
    have ht : 90-s+s=90 := Nat.sub_add_cancel (by omega)
    linear_combination 9*hl-ht
  have only (p : ℕ) (hp : p ∈ m.primeFactors) : p=11 := by
    refine repdigit_prime (h:=h) (Nat.prime_of_mem_primeFactors hp) (repunit_entry hm hp hA) ?_ hs
    rw [← hm9]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  have hm' : m.primeFactors={11} := by
    obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
    have hv : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqm,by omega⟩
    ext p
    rw [Finset.mem_singleton]
    exact ⟨only p,fun h => (h.trans (only q hv).symm) ▸ hv⟩
  rw [hF] at he
  exact conflict hm hm' hs he ha

end DecimalFixedPoint.Progression
