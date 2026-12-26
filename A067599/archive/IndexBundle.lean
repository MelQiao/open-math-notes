import IndexRays

/-! # Simultaneous control of all periods dividing one integer -/

namespace DecimalFixedPoint.Span

open Finset

variable {K W : ℕ} {S : Finset ℕ}

/-- The equality case is needed when no old index equals the reference. -/
theorem mass_inclusive {p e : ℕ} (hp : p.Prime) (he : e*(p-1) ≤ K) :
    p^e ∣ mass K := by
  have := hp.two_le
  unfold mass
  rcases hp.eq_two_or_odd with h|h
  · subst p
    simp only [Nat.reduceSub,mul_one] at he
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 he) _
  have hh := Nat.mul_le_mul_left e (show 2 ≤ p-1 by omega)
  have hm : e*p = e*(p-1)+e := by rw [← Nat.mul_succ, show (p-1).succ=p by omega]
  exact dvd_mul_of_dvd_left ((powers p e hp.pos).trans
    (Nat.factorial_dvd_factorial (by omega))) _

private theorem local_choice (hs : S.card ≤ K) (t p : ℕ) (hp : p.Prime) :
    ∃ i r : ℕ, p^i ∣ mass K ∧ p^i ∣ r ∧ ∀ z ∈ S, ¬ (t+r ≡ z [MOD p^(i+1)]) := by
  let e := K / (p-1)
  have hl : S.card < (e+1)*(p-1) := by
    rw [Nat.mul_comm]
    exact hs.trans_lt (Nat.lt_mul_div_succ K (by have := hp.two_le;omega))
  obtain ⟨i,hi,r,hd,hz⟩ := choose_digit hp t e hl
  exact ⟨i,r,mass_inclusive hp ((Nat.mul_le_mul_right _ hi).trans
    (Nat.div_mul_le_self K (p-1))),hd,hz⟩

/-- Each old point can stand for any number of congruence classes.
Every such class containing the new point must also contain t, and
its modulus must divide the certified mass. -/
theorem anchor_periods (hs : S.card ≤ K) (t : ℕ) (hw : 0 < W) :
    ∃ u : ℕ, ∀ z ∈ S, ∀ m, m ∣ W → t+u ≡ z [MOD m] → m ∣ u ∧ m ∣ mass K := by
  choose! i r hi hr hn using fun p (hp : p ∈ W.primeFactors) =>
    local_choice hs t p (Nat.prime_of_mem_primeFactors hp)
  let d (p : ℕ) := p^(i p+1)
  have hd : ∀ p ∈ W.primeFactors, d p ≠ 0 :=
    fun _ hp => (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'
  have hcop : Set.Pairwise (W.primeFactors : Set ℕ) (Function.onFun Nat.Coprime d) := by
    intro p hp q hq h
    exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr h).pow_left _).pow_right _
  let u := Nat.chineseRemainderOfFinset r d W.primeFactors hd hcop
  refine ⟨u, fun z hz m hm h => Nat.dvd_gcd_iff.mp ?_⟩
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ m).mpr
  intro p k hpp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hp : p ∈ W.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpp,(dvd_pow_self _ hk.ne').trans (hpk.trans hm),hw.ne'⟩
  have hu := u.property p hp
  have hl : k ≤ i p := by
    by_contra! hl
    have he := h.of_dvd ((Nat.pow_dvd_pow p (show i p+1 ≤ k from hl)).trans hpk)
    exact hn p hp z hz ((hu.symm.add_left t).trans he)
  have hu' := hu.of_dvd (Nat.pow_dvd_pow p (show k ≤ i p+1 by omega))
  have hf := Nat.pow_dvd_pow p hl
  exact Nat.dvd_gcd ((hu'.dvd_iff (dvd_refl _)).mpr (hf.trans (hr p hp))) (hf.trans (hi p hp))

end DecimalFixedPoint.Span
