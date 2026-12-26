import Weight

/-!
# The repeated part of every fixed point has bounded decimal length

Let s count the exponents equal to one. The number of decimal places used by
all the other blocks together is at most min(120+10s, 115+12s, 113+14s).
If the greatest prime occurs at least twice this also bounds n itself.
-/

namespace DecimalFixedPoint

/-- Length of the concatenated blocks for primes of multiplicity at least two. -/
def repeatedDigits (n : ℕ) :=
  ∑ p ∈ n.primeFactors with 2 ≤ n.factorization p,
    ((Nat.digits 10 p).length + (Nat.digits 10 (n.factorization p)).length)

/-- Product of the prime powers of multiplicity at least two. -/
def repeatedPart (n : ℕ) :=
  ∏ p ∈ n.primeFactors with 2 ≤ n.factorization p, p ^ n.factorization p

namespace Length
open OeisA67599

variable {k n p e : ℕ}

def many (n : ℕ) := n.primeFactors.filter fun p => 2 ≤ n.factorization p
def once (n : ℕ) := n.primeFactors.filter fun p => n.factorization p < 2

theorem separate (n : ℕ) (f : ℕ → ℕ) :
    (∏ p ∈ many n, f p) * (∏ p ∈ once n, f p) = ∏ p ∈ n.primeFactors, f p := by
  simpa only [many, once, not_le] using Finset.prod_filter_mul_prod_filter_not n.primeFactors
    (fun p => 2 ≤ n.factorization p) f

theorem places (n : ℕ) : (∏ p ∈ many n, width n p) = 10^repeatedDigits n := by
  simp only [many, repeatedDigits, width, shift, ← pow_add, Finset.prod_pow_eq_pow_sum]

theorem bound_part (hn : 2 ≤ n) (ha : a n = n) :
    repeatedPart n < 10^repeatedDigits n * 100^(few n 2) := by
  have h := fixed_size hn ha
  rw [← separate n (fun p => p^n.factorization p), ← separate n (width n), places] at h
  have h₁ : (∏ p ∈ once n, width n p) ≤ 100^(few n 2) * ∏ p ∈ once n, p^n.factorization p := by
    have per (p : ℕ) (hp : p ∈ once n) : width n p ≤ 100 * p^n.factorization p := by
      have hm := Finset.mem_filter.mp hp
      have he : n.factorization p = 1 := by
        have := exponent_pos hn hm.1
        have := hm.2
        omega
      rw [width, he, shift_digit (by decide : 0 < 1) (by decide), pow_one]
      have := shift_le (Nat.prime_of_mem_primeFactors hm.1).pos
      omega
    have h₂ := Finset.prod_le_prod' (s := once n) per
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h₂
    exact h₂
  apply (Nat.mul_lt_mul_right (show 0 < ∏ p ∈ once n, p^n.factorization p from
    Finset.prod_pos (fun p hp => pow_pos
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _))).mp
  rw [mul_assoc (10 ^ repeatedDigits n)]
  exact h.trans_le (Nat.mul_le_mul_left _ h₁)

-- Only the primes up through 251 can have a deficit.
def small : Finset ℕ := (Finset.range 252).filter Nat.Prime
def down (k p : ℕ) := if p ∈ small then (p^2)^k else 1
def up (k p : ℕ) :=
  if p ∈ small then max ((10*shift p)^(k+1)) ((p^2)^k) else 1

theorem positive (k p : ℕ) : 0 < down k p := by
  unfold down
  split
  · rename_i h
    exact pow_pos (pow_pos (Finset.mem_filter.mp h).2.pos _) _
  · decide

theorem le_up (k p : ℕ) : down k p ≤ up k p := by
  by_cases h : p ∈ small <;> simp [down,up,h]

theorem large (hp : 252 ≤ p) (hk : 5 ≤ k) :
    (10*shift p)^(k+1) ≤ (p^2)^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    by_cases h : p < 1000
    · have hd := (Nat.digits_length_le_iff (b := 10) (k := 3) (by decide) p).mpr h
      have ht : shift p ≤ 10^3 := Nat.pow_le_pow_right (by decide) hd
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 10 ht) 6).trans
        ((by decide : (10*10^3)^6 ≤ (252^2)^5).trans
          (Nat.pow_le_pow_left (Nat.pow_le_pow_left hp 2) 5))
    · have ht := shift_le (by omega : 0 < p)
      calc
        _ ≤ (100*p)^6 := Nat.pow_le_pow_left (by omega) 6
        _ = 1000^4 * p^6 := by ring
        _ ≤ p^4 * p^6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 4)
        _ = _ := by ring
  | succ k hk ih =>
    have ht := shift_le (by omega : 0 < p)
    rw [pow_succ _ (k+1), pow_succ (p^2)]
    exact Nat.mul_le_mul ih (by nlinarith)

theorem cost (hp : p.Prime) (hk : 5 ≤ k) :
    (10*shift p)^(k+1) * down k p ≤ (p^2)^k * up k p := by
  by_cases h : p ∈ small
  · rw [up, down, if_pos h, if_pos h, mul_comm]
    exact Nat.mul_le_mul_left _ (le_max_left _ _)
  · rw [up, down, if_neg h, if_neg h, mul_one, mul_one]
    apply large _ hk
    exact not_lt.mp (fun ht => h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hp⟩))

theorem growth (hp : 2 ≤ p) (he : 2 ≤ e) (hk : 5 ≤ k) :
    (shift e)^(k+1) ≤ 10^(k+1) * (p^(e-2))^k := by
  by_cases h : e < 10
  · rw [shift_digit (by omega) h]
    exact Nat.le_mul_of_pos_right _ (pow_pos (pow_pos (by omega) _) _)
  have hg : ∀ x : ℕ, 10 ≤ x → x^2 ≤ 2^(x-2) := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih =>
      rw [show x+1-2=x-2+1 by omega, pow_succ 2]
      nlinarith
  calc
    _ ≤ (10*e)^(k+1) := Nat.pow_le_pow_left (shift_le (by omega : 0 < e)) _
    _ = _ := mul_pow 10 e _
    _ ≤ 10^(k+1)*(e^2)^k := Nat.mul_le_mul_left _ (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((hg e (by omega)).trans (Nat.pow_le_pow_left hp _)) _)

theorem single (hp : p.Prime) (he : 2 ≤ e) (hk : 5 ≤ k) :
    (shift p * shift e)^(k+1) * down k p ≤ (p^e)^k * up k p := by
  rw [mul_pow]
  calc
    _ ≤ shift p ^ (k+1) * (10^(k+1) * (p^(e-2))^k) * down k p :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (growth hp.two_le he hk))
    _ = (p^(e-2))^k * ((10*shift p)^(k+1) * down k p) := by
      ring
    _ ≤ (p^(e-2))^k * ((p^2)^k * up k p) := Nat.mul_le_mul_left _ (cost hp hk)
    _ = _ := by rw [← mul_assoc, ← mul_pow, Nat.pow_sub_mul_pow _ he]

-- A finite product is an upper bound for every subproduct because
-- each ratio up/down is at least one.
theorem compare {s t : Finset ℕ} {b : ℕ} (ht : s ⊆ t)
    (h : (∏ p ∈ t, up k p) ≤ 10^b * ∏ p ∈ t, down k p) :
    (∏ p ∈ s, up k p) ≤ 10^b * ∏ p ∈ s, down k p := by
  rw [← Finset.prod_sdiff ht, ← Finset.prod_sdiff (f := down k) ht] at h
  have le : (∏ p ∈ t \ s, down k p) ≤ ∏ p ∈ t \ s, up k p :=
    Finset.prod_le_prod' (fun p _ => le_up k p)
  apply Nat.le_of_mul_le_mul_left _ (Finset.prod_pos (s := t \ s) (fun p _ => positive k p))
  rw [mul_left_comm _ (10^b)]
  exact le_trans (Nat.mul_le_mul_right _ le) h

theorem use_bound {s : Finset ℕ} {b : ℕ} (hs : many n ∩ small ⊆ s)
    (h : (∏ p ∈ s, up k p) ≤ 10^b * ∏ p ∈ s, down k p) :
    (∏ p ∈ many n, up k p) ≤ 10^b * ∏ p ∈ many n, down k p := by
  have h₁ : (∏ p ∈ many n ∩ small, up k p) = ∏ p ∈ many n, up k p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hx
    simp [up, show p ∉ small from fun h' => hx (Finset.mem_inter.mpr ⟨hp,h'⟩)]
  have h₂ : (∏ p ∈ many n ∩ small, down k p) = ∏ p ∈ many n, down k p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hx
    simp [down, show p ∉ small from fun h' => hx (Finset.mem_inter.mpr ⟨hp,h'⟩)]
  rw [← h₁, ← h₂]
  exact compare hs h

theorem given {b : ℕ} (hn : 2 ≤ n) (ha : a n = n) (hk : 5 ≤ k)
    (h : (∏ p ∈ many n, up k p) ≤ 10^b * ∏ p ∈ many n, down k p) :
    repeatedDigits n < b+2*k*few n 2 := by
  have per (p : ℕ) (hp : p ∈ many n) :
      width n p ^ (k+1) * down k p ≤ (p^n.factorization p)^k * up k p :=
    single (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2 hk
  have h₁ := Finset.prod_le_prod' (s := many n) per
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow, Finset.prod_pow, places] at h₁
  change (10^repeatedDigits n)^(k+1) * _ ≤ (repeatedPart n)^k * _ at h₁
  have h₂ := Nat.pow_lt_pow_left (bound_part hn ha) (by omega : k ≠ 0)
  have h₃ : 0 < ∏ p ∈ many n, down k p := Finset.prod_pos (fun p _ => positive k p)
  have h₄ := Nat.mul_pos (pow_pos (by decide : 0 < 10) b) h₃
  have h₅ := Nat.mul_lt_mul_of_lt_of_le h₂ h h₄
  have h₆ :
      (10^repeatedDigits n)^k * (∏ p ∈ many n, down k p) * 10^repeatedDigits n <
      (10^repeatedDigits n)^k * (∏ p ∈ many n, down k p) * 10^(b+2*k*few n 2) := by
    apply lt_of_eq_of_lt _ ((h₁.trans_lt h₅).trans_eq _)
    · rw [pow_succ]; ac_rfl
    · rw [mul_pow, pow_add, show (100:ℕ)=10^2 from rfl, ← pow_mul 10 2, ← pow_mul 10 (2*few n 2),
        show 2*few n 2*k=2*k*few n 2 by ring]
      ac_rfl
  apply Nat.lt_of_not_ge
  intro h'
  exact h₆.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h'))

end Length

open OeisA67599
open Length

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- Three simultaneous linear bounds for the digits occupied by all repeated factors. -/
theorem repeated_digits_le {n : ℕ} (hn : 2 ≤ n) (ha : a n = n) :
    repeatedDigits n ≤ 120 + 10*few n 2 ∧ repeatedDigits n ≤ 115 + 12*few n 2 ∧
      repeatedDigits n ≤ 113 + 14*few n 2 := by
  have hb : many n ∩ small ⊆ small := Finset.inter_subset_right
  have h₁ := given (k := 5) (b := 121) hn ha (by decide) (use_bound hb (by decide +kernel))
  have h₂ := given (k := 6) (b := 116) hn ha (by decide) (use_bound hb (by decide +kernel))
  have h₃ := given (k := 7) (b := 114) hn ha (by decide) (use_bound hb (by decide +kernel))
  omega

/-- Every fixed point is a bounded powerful part times s distinct primes. -/
theorem repeated_part_lt {n : ℕ} (hn : 2 ≤ n) (ha : a n = n) :
    repeatedPart n < 10^(120+12*few n 2) := by
  have h := bound_part hn ha
  rw [show (100:ℕ)=10^2 from rfl, ← pow_mul, ← pow_add] at h
  have := (repeated_digits_le hn ha).1
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- When the last prime is repeated, the number of digits of the entire
fixed point admits a quadratic bound in the number of singletons. -/
theorem repeated_last_lt {n q : ℕ} (hn : 2 ≤ n) (ha : a n = n) (hq : q ∈ n.primeFactors)
    (hmax : ∀ p ∈ n.primeFactors, p ≤ q) (he : 2 ≤ n.factorization q) :
    n < 10^(120+20*few n 2+2*(few n 2)^2) := by
  let s := few n 2
  have bound : q < 10^(9+2*s) := by
    have h := (repeated_bound hn ha hq he).1
    rw [pow_add, pow_mul]
    exact h.trans_le (Nat.mul_le_mul_right _ (by decide : 250000000 ≤ 10^9))
  have h₁ (p : ℕ) (hp : p ∈ once n) : width n p ≤ 10^(10+2*s) := by
    have hm := Finset.mem_filter.mp hp
    have he := exponent_pos hn hm.1
    have ht := hm.2
    have hh := (Nat.digits_length_le_iff (b := 10) (k := 9+2*s) (by decide) p).mpr
      ((hmax p hm.1).trans_lt bound)
    rw [width, shift_digit he (by omega), show 10+2*s = 9+2*s+1 by omega, pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hh)
  have h₂ := Finset.prod_le_prod' (s := once n) h₁
  rw [Finset.prod_const, ← pow_mul] at h₂
  have h₃ := fixed_size hn ha
  rw [← Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0), ← separate n (width n),
    places] at h₃
  have h₄ := h₃.trans_le (Nat.mul_le_mul_left _ h₂)
  rw [← pow_add] at h₄
  have hh : repeatedDigits n ≤ 120 + 10*s := (repeated_digits_le hn ha).1
  apply h₄.trans_le
  apply Nat.pow_le_pow_right (by decide)
  change repeatedDigits n + (10+2*s)*s ≤ 120+20*s+2*s^2
  nlinarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- In particular if the last digit is 1, remove the contributions of 2 and 5. -/
theorem coprime_repeated_digits {n : ℕ} (hn : 2 ≤ n) (ha : a n = n) (hc : n % 10 = 1) :
    repeatedDigits n ≤ 95 + 14*few n 2 := by
  let t := small \ {2,5}
  have hb : many n ∩ small ⊆ t := by
    intro p hp
    have hm := (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1
    apply Finset.mem_sdiff.mpr
    refine ⟨(Finset.mem_inter.mp hp).2,?_⟩
    have hd := Nat.dvd_of_mem_primeFactors hm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl) <;> omega
  have h := given (k := 7) (b := 96) hn ha (by decide) (use_bound hb (by unfold t; decide +kernel))
  omega

/-- If the last digit is one, two small primes are excluded from the product. -/
theorem coprime_repeated_part_lt {n : ℕ} (hn : 2 ≤ n) (ha : a n = n) (hc : n % 10 = 1) :
    repeatedPart n < 10^(95+16*few n 2) := by
  have h := bound_part hn ha
  rw [show (100:ℕ)=10^2 from rfl, ← pow_mul, ← pow_add] at h
  have := coprime_repeated_digits hn ha hc
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end DecimalFixedPoint
