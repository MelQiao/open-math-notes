import Triple
import Progression

/-!
# The three-prime case p*r²*q

The two intervals below do not use a bound on q or any computation
of discrete logarithms. See MiddleSquare.cpp for the separate enumeration.
-/

namespace DecimalFixedPoint.Middle

open OeisA67599 Progression

variable {p r q d : ℕ}

def coeff (p r : ℕ) := 10*(((10*p+1)*shift r+r)*10+2)

theorem encode (hp : p.Prime) (hr : r.Prime) (hl : p < r) :
    10*a (p*r^2) = coeff p r := by
  have he := encode_pair hp hr hl (show 1 ≤ 1 from le_rfl) (show 1 ≤ 2 by decide)
  rw [pow_one] at he
  rw [he,coeff]
  change 10*(((p*shift 1+1)*shift r+r)*shift 2+2) = _
  rw [shift_digit (by decide : 0 < 1) (by decide),
    shift_digit (by decide : 0 < 2) (by decide),Nat.mul_comm p]

private theorem scale (k : ℕ) (hk : r < 10^k) : shift r ≤ 10^k :=
  Nat.pow_le_pow_right (by decide)
    ((Nat.digits_length_le_iff (b := 10) (k := k) (by decide) r).mpr hk)

private theorem bounds (hp : p.Prime) (hr : r.Prime) (hl : p < r)
    (hlo : 10*a (p*r^2)+10 < p*r^2) (hhi : p*r^2 ≤ 100*a (p*r^2)+10)
    (hd : fits (p*r^2) d) :
    3 ≤ p ∧ p ≠ 5 ∧ p*r^2 < 10^14 ∧
    (3163 ≤ r ∧ r ≤ 32312 ∨ 100003 ≤ r ∧ r ≤ 101819 ∧ p ≤ 1833) := by
  have nd : ¬p ∣ 10 := by
    intro ht
    have h := Nat.dvd_gcd ht (Nat.dvd_sub (dvd_mul_right p (r^2)) ht)
    rw [(coprime hd).gcd_eq_one] at h
    exact hp.not_dvd_one h
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    by_contra! h
    exact nd (by rw [show p=2 by omega];decide)
  refine ⟨hp3,fun h => nd (by rw [h];decide),?_,?_⟩
  · have hh := Triple.bound hp hr hl (show 1 ≤ 1 from le_rfl) (le_refl 2)
    simpa only [pow_one] using hh (by simpa only [pow_one] using hhi)
  have he := encode hp hr hl
  unfold coeff at he
  have low : 1000*shift r < r^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    nlinarith only [hlo,he]
  have high : p*r^2 ≤ 10000*p*shift r + 1000*shift r + 1000*r + 210 := by
    linarith only [hhi,he]
  have high' : 3*r^2 ≤ 31000*shift r + 1000*r + 210 := by
    by_cases h : 10000*shift r ≤ r^2
    · have hw := Nat.mul_le_mul_right (r^2-10000*shift r) hp3
      rw [Nat.mul_sub,Nat.mul_sub] at hw
      have := Nat.mul_le_mul_left p h
      rw [show 10000*p*shift r=p*(10000*shift r) by ring] at high
      omega
    omega
  have h₀ : 1000 < r := by
    have ht := Nat.mul_lt_mul_of_pos_left (lt_shift r) (by decide : 0 < 1000)
    rw [pow_two] at low
    exact Nat.lt_of_mul_lt_mul_right (ht.trans low)
  have h₁ : 3163 ≤ r := by
    have hs : 10^4 ≤ shift r :=
      Nat.pow_le_pow_right (by decide)
        ((Nat.lt_digits_length_iff (b := 10) (k := 3) (by decide) r).mpr h₀.le)
    by_contra! h
    have := Nat.pow_le_pow_left (show r ≤ 3162 by omega) 2
    omega
  by_cases h : r < 100000
  · left
    refine ⟨h₁,?_⟩
    have := scale 5 h
    by_contra! h'
    have := Nat.mul_le_mul_right r (show 32313 ≤ r by omega)
    rw [pow_two] at high'
    omega
  right
  have hr0 : 100003 ≤ r := by
    have := hr.eq_two_or_odd
    have hn : r ≠ 100001 := by
      intro ht
      exact (hr.eq_one_or_self_of_dvd 11 (by rw [ht];decide)).elim (by decide) (by omega)
    omega
  have hr' : r < 10^6 := by
    have hs := shift_le hr.pos
    by_contra! h'
    have := Nat.mul_le_mul_right r h'
    rw [pow_two] at high'
    omega
  have hs := scale 6 hr'
  have h₂ : r ≤ 101819 := by
    by_contra! h'
    have := Nat.mul_le_mul_right r (show 101820 ≤ r by omega)
    rw [pow_two] at high'
    omega
  refine ⟨hr0,h₂,?_⟩
  by_contra! h'
  have hl' := Nat.mul_le_mul_right r hr0
  have hv := Nat.mul_le_mul_left p hs
  have hw := Nat.mul_le_mul_right (r^2-10000000000) (show 1834 ≤ p by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at hw
  rw [show 10000*p*shift r=10000*(p*shift r) by ring] at high
  rw [pow_two] at hw high
  omega


/-- Exact bounds and a single residue class, without imposing a size limit on q. -/
theorem classify (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hl : p < r) (ht : r < q) :
    a (p*r^2*q) = p*r^2*q ↔
      3 ≤ p ∧ p ≠ 5 ∧ p*r^2 < 10^14 ∧
      (3163 ≤ r ∧ r ≤ 32312 ∨ 100003 ≤ r ∧ r ≤ 101819 ∧ p ≤ 1833) ∧
      coeff p r+10 < p*r^2 ∧ p*r^2 ≤ 10*coeff p r+10 ∧
      ∃ d t : ℕ, 1 ≤ d ∧ d ≤ period (p*r^2) ∧ fits (p*r^2) d ∧
        q = term (p*r^2) (d+period (p*r^2)*t) := by
  have hm := hp.two_le.trans (Nat.le_mul_of_pos_right p (pow_pos hr.pos 2))
  have hx (z : ℕ) (hz : z ∈ (p*r^2).primeFactors) : z < q := by
    have hz' := Nat.prime_of_mem_primeFactors hz
    rcases hz'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hz) with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hz' hp).mp h).trans_lt (hl.trans ht)
    · exact ((Nat.prime_dvd_prime_iff_eq hz' hr).mp (hz'.dvd_of_dvd_pow h)).trans_lt ht
  rw [fixed_iff hm hq hx,← encode hp hr hl,← Nat.mul_assoc]
  constructor
  · rintro ⟨hlo,hhi,d,t,hd,hd',hf,he⟩
    obtain ⟨ha,hb,hc,hr'⟩ := bounds hp hr hl hlo hhi hf
    exact ⟨ha,hb,hc,hr',hlo,hhi,d,t,hd,hd',hf,he⟩
  · exact fun h => h.2.2.2.2

/-- The same residue d % g has to work for all divisors of b. This is
the exclusion criterion used by the independent verifier. -/
theorem projection {b c u h g : ℕ} (hc : c ≤ b) (hd : b ∣ c*10^d+1)
    (hu : u ∣ b) (hh : 10^h ≡ 1 [MOD u]) (hg : g ∣ h) :
    (b-c)^(h/g)*(10^(h/g))^(d%g) ≡ 1 [MOD u] := by
  have hunit : (b-c)*10^d ≡ 1 [MOD b] := by
    apply Nat.ModEq.add_left_cancel' (c*10^d)
    rw [← add_mul,Nat.add_sub_of_le hc]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right b _)).trans
      (Nat.modEq_zero_iff_dvd.mpr hd).symm
  have ha := (hunit.of_dvd hu).pow (h/g)
  rw [mul_pow,← pow_mul,Nat.mul_comm d,pow_mul,one_pow] at ha
  have ht : (10^(h/g))^g ≡ 1 [MOD u] := by
    rw [← pow_mul,Nat.div_mul_cancel hg]
    exact hh
  have hv := (ht.pow (d/g)).mul_left ((10^(h/g))^(d%g))
  rw [← pow_mul (10^(h/g)) g (d/g),← pow_add,Nat.mod_add_div,one_pow,mul_one] at hv
  exact (hv.symm.mul_left _).trans ha

end DecimalFixedPoint.Middle
