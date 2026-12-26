import MarkedProduct

/-! # Each change can at most double the available number of places -/

namespace DecimalFixedPoint.Marks

open OeisA67599 Length

variable {n q i : ℕ}

def places (p i : ℕ) := (Nat.digits 10 (trunc p i).natAbs).length

def size (n i : ℕ) := 96 + 16*few n 2 + ∑ p ∈ once n, places p i

def hits (n i : ℕ) := ∑ p ∈ once n, atPos p i

theorem places_le (p : ℕ) (hp : p ∈ once n) (i : ℕ) : places p i ≤ i+1 := by
  have h := prime_end (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  exact (Nat.digits_length_le_iff (b:=10) (by decide) _).mpr (trunc_bounds h i).2

theorem start (n : ℕ) : size n 0 ≤ 96+17*few n 2 := by
  have h := Finset.sum_le_card_nsmul (once n) (fun p => places p 0) 1
    (fun p hp => places_le p hp 0)
  rw [smul_eq_mul,mul_one] at h
  change _ ≤ few n 2 at h
  unfold size
  omega

theorem upper (hn : 2 ≤ n) (ha : a n = n) (hc : n%10 = 1) (i : ℕ) :
    (repeatedPart n + 11) * (∏ p ∈ once n, (trunc p i).natAbs) < 10^size n i := by
  have hb := coprime_repeated_part_lt hn ha hc
  have hx : 10^2 ≤ 10^(95+16*few n 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h : repeatedPart n + 11 < 10^(96+16*few n 2) := by
    rw [show 96+16*few n 2=95+16*few n 2+1 by omega,pow_succ]
    norm_num at hx
    omega
  have hp : (∏ p ∈ once n, (trunc p i).natAbs) ≤ 10^(∑ p ∈ once n, places p i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun p _ => (lt_shift _).le)
  unfold size
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ hp).trans_lt (Nat.mul_lt_mul_of_pos_right h (by positivity))

theorem double (hn : 2 ≤ n) (ha : a n = n) (hc : n%10 = 1) (hq : q ∈ once n)
    (he : (n:ℤ) ≡ 10*(q:ℤ)+1 [ZMOD (10:ℤ)^(i+1)]) :
    size n (i+1) ≤ size n i * 2^hits n i := by
  have hh : i+1 < size n i := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    ((product_lower hn ha hq i he).trans_lt (upper hn ha hc i))
  have hs (p : ℕ) (hp : p ∈ once n) :
      places p (i+1) ≤ places p i + size n i * atPos p i := by
    by_cases h : atPos p i = 0
    · simp only [places,trunc_stable h,Nat.mul_zero,h,Nat.add_zero,le_refl]
    have h' := Nat.le_mul_of_pos_right (size n i) (Nat.pos_of_ne_zero h)
    have := places_le p hp (i+1)
    omega
  have hr := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hr
  have hg : 1 + hits n i ≤ 2^hits n i := by
    rw [add_comm]
    exact Nat.lt_two_pow_self
  apply le_trans _ (Nat.mul_le_mul_left _ hg)
  rw [mul_add,mul_one]
  change 96 + 16*few n 2 + _ ≤ 96 + 16*few n 2 + _ + size n i*hits n i
  rw [add_assoc (96 + 16*few n 2)]
  exact Nat.add_le_add_left hr _

theorem finish (hn : 2 ≤ n) (ha : a n = n) (hc : n%10 = 1)
    (hmax : ∀ p ∈ once n, p < 10^i) :
    (Nat.digits 10 n).length ≤ size n i := by
  apply (Nat.digits_length_le_iff (b:=10) (by decide) n).mpr
  have h := upper hn ha hc i
  have he : (∏ p ∈ once n, (trunc p i).natAbs) = ∏ p ∈ once n, p := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [trunc_done (hmax p hp)]
    rfl
  rw [he] at h
  exact lt_of_le_of_lt ((factor_once hn).le.trans (Nat.mul_le_mul_right _ (by omega))) h

theorem hits_bound (hn : 2 ≤ n) (ha : a n = n) (k : ℕ) :
    (∑ i ∈ Finset.range k, hits n i) + few n 2 ≤ count n + 1 := by
  have ht := inside hn ha
  unfold hits
  rw [Finset.sum_comm]
  have hs := Finset.sum_le_sum (s:=once n) (fun p hp =>
    sum_atPos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos k)
  rw [Finset.sum_add_distrib, Finset.sum_const,smul_eq_mul,mul_one] at hs
  change _ ≤ _ + few n 2 at hs
  omega

end DecimalFixedPoint.Marks
