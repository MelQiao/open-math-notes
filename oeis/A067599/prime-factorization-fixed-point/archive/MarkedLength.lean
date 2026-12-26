import MarkedGrowth

/-! # Fixed points must have many adjacent pairs between 05 and 94 -/

namespace DecimalFixedPoint.Marks

open OeisA67599 Length

variable {n q : ℕ}

private theorem quadratic (s : ℕ) : 120+20*s+2*s^2 ≤ 120*2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ 2 s]
    nlinarith

private theorem linear (s : ℕ) (hs : 0 < s) : 96+17*s ≤ 120*2^(s-1) := by
  cases s with
  | zero => omega
  | succ s =>
    rw [Nat.add_sub_cancel]
    induction s with
    | zero => decide
    | succ s ih =>
      rw [pow_succ]
      omega

private theorem iterate (hn : 2 ≤ n) (ha : a n = n) (hq : q ∈ once n)
    {a₀ : ℕ} (hs : n = (a₀*shift q+q)*10+1) (k : ℕ) (hk : k ≤ (Nat.digits 10 q).length) :
    size n k ≤ (96+17*few n 2)*2^(∑ i ∈ Finset.range k, hits n i) := by
  induction k with
  | zero => simpa using start n
  | succ k ih =>
    have he : (n:ℤ) ≡ 10*(q:ℤ)+1 [ZMOD (10:ℤ)^(k+1)] := by
      have hd : (10:ℤ)^(k+1) ∣ (10:ℤ)^((Nat.digits 10 q).length+1) :=
        pow_dvd_pow _ (by omega)
      symm
      apply Int.modEq_iff_dvd.mpr
      apply hd.trans
      refine ⟨(a₀ : ℤ),?_⟩
      rw [hs,shift]
      push_cast
      ring
    rw [Finset.sum_range_succ, pow_add, ← mul_assoc]
    exact (double hn ha (by omega) hq he).trans (Nat.mul_le_mul_right _ (ih (by omega)))

/-- The singleton branch keeps the gain from every additional exponent one. -/
theorem last (hn : 2 ≤ n) (ha : a n = n) (hq : q ∈ once n)
    (hmax : ∀ p ∈ n.primeFactors, p ≤ q) {a₀ : ℕ} (hs : n = (a₀*shift q+q)*10+1) :
    (Nat.digits 10 n).length ≤ (96+17*few n 2) * 2^(count n+1-few n 2) := by
  let k := (Nat.digits 10 q).length
  have hb : ∀ p ∈ once n, p < 10^k :=
    fun p hp => lt_of_le_of_lt (hmax p (Finset.mem_filter.mp hp).1) (lt_shift q)
  refine (finish hn ha (by omega) hb).trans ((iterate hn ha hq hs k le_rfl).trans ?_)
  have ht := hits_bound hn ha k
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Every A067599 fixed point of D digits has at least log₂(D/120) marked pairs. -/
theorem length_bound (hn : 2 ≤ n) (ha : a n = n) :
    (Nat.digits 10 n).length ≤ 120*2^count n := by
  have ht := inside hn ha
  have hb : few n 2 ≤ count n := by omega
  obtain ⟨l,q,hd⟩ := Tail.split_factors hn
  have hs := (Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _)
  rw [hd, List.pairwise_append] at hs
  have hmem (p : ℕ) : p ∈ n.primeFactors ↔ p ∈ l ∨ p = q := by
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList,← List.mem_dedup,hd]
    simp
  have hq := (hmem q).mpr (.inr rfl)
  have hmax (p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ q := by
    rcases (hmem p).mp hp with h|rfl
    · exact hs.2.2 p h q (by simp)
    exact le_rfl
  by_cases h : 2 ≤ n.factorization q
  · have hh := (Nat.digits_length_le_iff (b:=10) (by decide) n).mpr
      (repeated_last_lt hn ha hq hmax h)
    exact hh.trans ((quadratic _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb)))
  have he : n.factorization q = 1 := by have := exponent_pos hn hq; omega
  have hh : q ∈ once n := Finset.mem_filter.mpr ⟨hq,by omega⟩
  have hc : 0 < few n 2 := Finset.card_pos.mpr (show (once n).Nonempty from ⟨q,hh⟩)
  have hw := (Tail.suffix hn ha hd).2
  rw [he,shift_digit (by decide : 0 < 1) (by decide)] at hw
  refine (last hn ha hh hmax hw).trans ((Nat.mul_le_mul_right _ (linear _ hc)).trans ?_)
  rw [mul_assoc,← pow_add,show few n 2 - 1 + (count n + 1 - few n 2) = count n by omega]

end DecimalFixedPoint.Marks
