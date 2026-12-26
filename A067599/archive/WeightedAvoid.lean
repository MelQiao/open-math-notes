import PeriodCost
import Progression

/-!
# A weighted test for rough terms of the decimal progression

The two sums over a complete period and the expansion cost are inputs.
Only the passage from them to a short block of actual quotients is made here.
-/

namespace DecimalFixedPoint.Sieve

open Finset

def hits (P : Finset ℕ) (q : ℕ) := (P.filter (fun p => p ∣ q)).card

variable {ι : Type*} {I : Finset ι} {M T : ℕ}
  {k : ι → ℕ} {H : ι → ℝ} {f : ι → ℕ → ℝ} {δ : ℝ}

private theorem transfer {v : ℕ → ℝ}
    (hM : 0 < M) (he : ∀ t, v t = ∑ i ∈ I, f i t)
    (hk : ∀ i ∈ I, k i ∣ M)
    (hf : ∀ i ∈ I, ∀ x y : ℕ, x ≡ y [MOD k i] → f i x = f i y)
    (hb : ∀ i ∈ I, ∀ t, |f i t| ≤ H i)
    (hc : 8 * ∑ i ∈ I, (k i:ℝ)*H i ≤ (T:ℝ)*δ^2)
    (hv : ∑ t ∈ range M, v t ≤ (M:ℝ)*(δ - 7/8*δ^2)) (s : ℕ) :
    ∑ t ∈ range T, v (s+t) ≤ (T:ℝ)*(δ - 5/8*δ^2) := by
  have ha := sum_le_sum (s := I) (fun i hi =>
    period_cost hM (hk i hi) (hf i hi) (hb i hi) s T)
  simp only [sum_add_distrib,← mul_sum, mul_assoc (2:ℝ)] at ha
  have hsum (a n : ℕ) :
      (∑ i ∈ I, ∑ t ∈ range n, f i (a+t)) = ∑ t ∈ range n, v (a+t) := by
    simp only [he]
    rw [sum_comm]
  have hz := hsum 0 M
  simp only [zero_add] at hz
  rw [hsum s T,hz] at ha
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hM)
  linarith only [ha,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) T)]

theorem weighted_avoid {Q : ℕ → ℕ} {P : Finset ℕ} {g : ℕ → ℝ}
    (hM : 0 < M) (hδ : 0 < δ)
    (he : ∀ t, δ*(g t)^2 + 8*(hits P (Q t):ℝ)*(1-g t)^2 = ∑ i ∈ I, f i t)
    (hk : ∀ i ∈ I, k i ∣ M)
    (hf : ∀ i ∈ I, ∀ x y : ℕ, x ≡ y [MOD k i] → f i x = f i y)
    (hb : ∀ i ∈ I, ∀ t, |f i t| ≤ H i)
    (hc : 8 * ∑ i ∈ I, (k i:ℝ)*H i ≤ (T:ℝ)*δ^2)
    (hg : ∑ t ∈ range M, (g t)^2 ≤ (M:ℝ)*(1-δ))
    (hw : ∑ t ∈ range M, (hits P (Q t):ℝ)*(1-g t)^2 ≤ (M:ℝ)*δ^2/64)
    (s : ℕ) :
    (T:ℝ)*δ/2 ≤ ((range T).filter (fun t => hits P (Q (s+t)) = 0)).card := by
  let v := fun t => δ*(g t)^2 + 8*(hits P (Q t):ℝ)*(1-g t)^2
  have hv : ∑ t ∈ range M, v t ≤ (M:ℝ)*(δ - 7/8*δ^2) := by
    simp only [v,sum_add_distrib,mul_assoc (8:ℝ),← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hg hδ.le,hw]
  have ht := transfer hM he hk hf hb hc hv s
  have hpt (t : ℕ) : δ ≤ v t + δ^2/8 + (if hits P (Q t) = 0 then δ else 0) := by
    unfold v
    split
    · have hx : 0 ≤ δ*g t ^ 2 + 8*(hits P (Q t):ℝ)*(1-g t)^2 := by positivity
      linarith only [hx,sq_nonneg δ]
    · rename_i hh
      have h1 : (1:ℝ) ≤ hits P (Q t) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
      have hs := mul_le_mul_of_nonneg_right h1 (sq_nonneg (1-g t))
      linarith only [hs,sq_nonneg (δ-8*(1-g t)),mul_nonneg hδ.le (sq_nonneg (1-g t))]
  have hs := sum_le_sum (s := range T) (fun t _ => hpt (s+t))
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter] at hs
  apply le_of_mul_le_mul_right _ hδ
  linarith only [hs,ht]

open Progression OeisA67599

/-- Apply the count to actual integral quotients. The last implication records
the further size condition needed to conclude primality by trial division. -/
theorem rough_quotient {m d Z : ℕ} {P : Finset ℕ}
    (hp : ∀ p : ℕ, p.Prime → p ≤ Z → p ∈ P)
    (hd : fits m d) (hm : m ≤ d)
    (hlo : 10*a m+10 < m) (hhi : m ≤ 100*a m+10)
    (hc : 0 < ((range T).filter (fun t => hits P (term m (d+period m*t)) = 0)).card) :
    ∃ t < T, let e := d+period m*t
             let q := term m e
             fits m e ∧ (Nat.digits 10 q).length = e ∧ m < q ∧
               (∀ p : ℕ, p.Prime → p ≤ Z → ¬p ∣ q) ∧
               (q < (Z+1)^2 → q.Prime ∧ a (m*q) = m*q) := by
  obtain ⟨t,ht⟩ := card_pos.mp hc
  obtain ⟨ht,hh⟩ := mem_filter.mp ht
  let e := d+period m*t
  let q := term m e
  have he : fits m e := (fits_iff hd).mpr (by
    rw [Nat.modEq_iff_dvd' (show d ≤ e by unfold e; omega)]
    unfold e
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _)
  have hme : m ≤ e := by unfold e; omega
  have hlen : (Nat.digits 10 q).length = e := digits he (by omega) hlo hhi
  have hq : m < q := by
    have h' := Nat.lt_pow_self (n := e-2) (show 1 < 10 by decide)
    have h'' := (Nat.lt_digits_length_iff (b := 10) (k := e-1) (by decide) q).mp
      (by rw [hlen]; omega)
    rw [show e-1 = e-2+1 by omega, pow_succ] at h''
    omega
  have hn (p : ℕ) (h : p.Prime) (hz : p ≤ Z) (hu : p ∣ q) : False := by
    have hpos : 0 < hits P q := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp p h hz,hu⟩⟩
    exact hpos.ne' hh
  refine ⟨t,mem_range.mp ht,he,hlen,hq,hn,fun hs => ?_⟩
  have hprime : q.Prime := by
    by_contra ha
    have hv := Nat.minFac_sq_le_self (show 0 < q by omega) ha
    have hx : q.minFac ≤ Z := by
      by_contra! h
      exact (hv.trans_lt hs).not_ge (Nat.pow_le_pow_left (show Z+1 ≤ q.minFac by omega) _)
    exact hn _ (Nat.minFac_prime (by omega)) hx (Nat.minFac_dvd _)
  refine ⟨hprime, (last_prime_iff (by omega : 2 ≤ m) hprime (fun _ hi =>
    lt_of_le_of_lt (Nat.le_of_mem_primeFactors hi) hq)).mpr ?_⟩
  rw [shift,hlen]
  exact Nat.mul_div_cancel' he

end DecimalFixedPoint.Sieve
