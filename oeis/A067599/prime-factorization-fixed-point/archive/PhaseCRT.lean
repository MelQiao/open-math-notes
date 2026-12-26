import FewCover

/-! # Choosing one index for two coprime sets of periods -/

namespace DecimalFixedPoint.Span

open Rays

variable {s : Series} {P a c M N j k t f : ℕ}

private theorem align (hm : 0 < M) (hn : 0 < N) (hc : M.Coprime N) (a : ℕ) :
    ∃ j, N ∣ a+M*j := by
  obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder hc a 0
  have he : a ≤ u+M*N*a :=
    (Nat.le_mul_of_pos_left a (Nat.mul_pos hm hn)).trans (Nat.le_add_left _ _)
  have h₁ : u+M*N*a ≡ a [MOD M] := by
    simpa only [add_zero] using hu.add (Nat.modEq_zero_iff_dvd.mpr
      (show M ∣ M*N*a from dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' he).mp h₁.symm
  refine ⟨j,?_⟩
  rw [← hj,Nat.add_sub_of_le he]
  exact dvd_add (Nat.modEq_zero_iff_dvd.mp hv)
    (dvd_mul_of_dvd_left (dvd_mul_left N M) a)

theorem two_phases (hm : 0 < M) (hn : 0 < N) (hc : 0 < c)
    (h : M.Coprime N) (h' : c.Coprime N) (a t : ℕ) :
    ∃ r, ∀ i, (∃ x, r+M*N*i = t+M*x) ∧ N ∣ c*(r+M*N*i)+a := by
  obtain ⟨j,hj⟩ := align (Nat.mul_pos hc hm) hn (h'.mul_left h) (c*t+a)
  refine ⟨t+M*j,fun i => ⟨⟨j+N*i,by ring⟩,?_⟩⟩
  rw [show c*(t+M*j+M*N*i)+a = c*t+a+c*M*j+c*M*N*i by ring]
  exact dvd_add hj (dvd_mul_of_dvd_left (dvd_mul_left N (c*M)) i)

set_option exponentiation.threshold 2600 in
theorem short_order (hm : 0 < M) (he : M < 2^2500)
    (hh : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 419)
    (hs : M ∣ P^j) : M ∣ mass (2^20) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases hz : e = 0
  · simp [hz]
  have hu := hh p hp (hp.dvd_of_dvd_pow ((dvd_pow_self p hz).trans (hd.trans hs)))
  have hb : e < 2500 := by
    have := lt_of_le_of_lt ((Nat.pow_le_pow_left hp.two_le e).trans
      (Nat.le_of_dvd hm hd)) he
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp this
  apply prime_mass hp
  have := Nat.mul_le_mul_left e (show p-1 ≤ 418 by omega)
  omega

theorem small_phase (hint : ∀ i, s.b ∣ s.num i) (hd : 0 < s.d)
    (ht : 0 < s.term t ∧ s.term t < 2^2500)
    (hh : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 419)
    (hs : safe (s.term t) s.step (mass (2^20)))
    (x : ℕ) : Clean s (t+P^j*x) (P^j) := by
  intro k hk
  let f := Nat.gcd (s.term (t+P^j*x)) (s.term (t+P^j*x+k))
  change f = 1
  have hx : s.b*f ∣ s.num (t+P^j*x) :=
    (Nat.dvd_div_iff_mul_dvd (hint _)).mp (Nat.gcd_dvd_left _ _)
  have hv := extract hx ((Nat.dvd_div_iff_mul_dvd (hint _)).mp
    (show f ∣ s.term (t+P^j*x+k) from Nat.gcd_dvd_right _ _))
  have hw := (cycles.mpr hv).trans hk
  have hc := ((cycles.mp (dvd_mul_of_dvd_left hw x)).mul_left
    (10^(s.d+s.step*t))).mul_left s.c
  rw [mul_one,← pow_add,add_assoc s.d,← mul_add] at hc
  have hf : f ∣ s.term t :=
    (Nat.dvd_div_iff_mul_dvd (hint _)).mpr (((hc.add_right 1).dvd_iff (dvd_refl _)).mp hx)
  have h0 := Nat.pos_of_dvd_of_pos hf ht.1
  obtain ⟨b,hb,hf',hb'⟩ := repeat_le hint hd hf h0
  have hd' := cycles.mpr (extract ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hf)
    ((Nat.dvd_div_iff_mul_dvd (hint _)).mp hb'))
  have ho := Nat.pos_of_dvd_of_pos hd' hb
  have hm := short_order ho
    ((Nat.le_of_dvd hb hd').trans_lt (hf'.trans_lt ((Nat.le_of_dvd ht.1 hf).trans_lt ht.2)))
    hh hw
  exact hs f hf ((cycles.mp hm).of_dvd (dvd_mul_left _ _))

end DecimalFixedPoint.Span
