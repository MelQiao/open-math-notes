import Length
import Tail

/-!
# Eliminating the last prime of multiplicity one

When there is only one singleton and it is the largest prime, the cofactor
is below 10^111 and powerful. The exact equation below is also sufficient.
-/

namespace DecimalFixedPoint

open OeisA67599

/-- Append any larger prime to a nontrivial cofactor. -/
theorem append_prime {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    (hmax : ∀ p ∈ m.primeFactors, p < q) :
    a (m*q) = (a m * shift q + q)*10 + 1 := by
  have hn : 2 ≤ m*q := hm.trans (Nat.le_mul_of_pos_right m hq.pos)
  have hl (p : ℕ) (hp : p ∈ m.primeFactorsList) : p < q :=
    hmax p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
  have hs : (m*q).primeFactorsList = m.primeFactorsList ++ [q] := by
    have h := Nat.perm_primeFactorsList_mul (by omega : m ≠ 0) hq.ne_zero
    rw [Nat.primeFactorsList_prime hq] at h
    apply h.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
      (Nat.primeFactorsList_sorted _).pairwise
    rw [List.pairwise_append]
    exact ⟨(Nat.primeFactorsList_sorted m).pairwise, by simp, by
      simpa using (show ∀ p ∈ m.primeFactorsList, p ≤ q from fun p hp => (hl p hp).le)⟩
  have hd : List.Disjoint m.primeFactorsList [q] := by
    intro p hp h
    exact (hl p hp).ne (List.mem_singleton.mp h)
  have hq' : q ∉ m.primeFactorsList := fun h => lt_irrefl q (hl q h)
  have he : m.primeFactorsList.count q = 0 := List.count_eq_zero_of_not_mem hq'
  have hmap : m.primeFactorsList.dedup.flatMap (fun p => [p,(m.primeFactorsList ++ [q]).count p])
      = m.primeFactorsList.dedup.flatMap (fun p => [p,m.primeFactorsList.count p]) := by
    apply List.flatMap_congr
    intro p hp
    have h := (hl p (List.mem_dedup.mp hp)).ne
    simp [List.count_append, h.symm]
  simp only [a, if_neg (not_lt.mpr hm), if_neg (not_lt.mpr hn), hs, hd.dedup_append,
    show [q].dedup = [q] by simp, List.flatMap_append, hmap]
  rw [Nat.primeFactorsList_count_eq] at he
  simp [List.count_append, he, concatenateNats, shift]

/-- The final equation in the cofactor and the largest prime.
This equivalence does not assume that any other exponent is large. -/
theorem last_prime_iff {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    (hmax : ∀ p ∈ m.primeFactors, p < q) :
    a (m*q) = m*q ↔ (m-10)*q = 10*a m*shift q + 1 := by
  rw [append_prime hm hq hmax, Nat.sub_mul]
  have : (a m * shift q + q)*10 = 10*a m*shift q + 10*q := by ring
  omega

theorem prefix_range {m q : ℕ} (hq : q.Prime)
    (he : (m-10)*q = 10*a m*shift q + 1) :
    10*a m + 10 < m ∧ m ≤ 100*a m + 10 := by
  have h₀ := Nat.mul_le_mul_left (10*a m) (lt_shift q).le
  have h₁ := Nat.mul_le_mul_left (10*a m) (shift_le hq.pos)
  have h₂ : 10*a m*(10*q) = 100*a m*q := by ring
  have h₃ := hq.two_le
  constructor
  · by_contra! h
    have := Nat.mul_le_mul_right q (show m-10 ≤ 10*a m by omega)
    omega
  · by_contra! h
    have := Nat.mul_le_mul_right q (show 100*a m + 1 ≤ m-10 by omega)
    rw [Nat.add_mul, one_mul] at this
    omega

theorem fixed_not_prime {n : ℕ} (ha : a n = n) (hp : n.Prime) : False := by
  have h := hp.two_le
  simp only [a, if_neg (not_lt.mpr h), Nat.primeFactorsList_prime hp,
    show [n].dedup = [n] by simp] at ha
  have he : (List.count n [n]) = 1 := by simp
  simp only [List.flatMap_cons, List.flatMap_nil, he, List.append_nil, List.foldl_cons,
    List.foldl_nil, concatenateNats, zero_mul, zero_add] at ha
  change n*10+1 = n at ha
  omega

open Length

/-- Either n is bounded by a fixed power of ten or it is obtained by
appending one prime to a bounded powerful integer. -/
theorem small_or_powerful_prefix {n : ℕ} (hn : 2 ≤ n) (ha : a n = n) (hf : few n 2 ≤ 1) :
    n < 10^142 ∨ ∃ m q : ℕ, n = m*q ∧ m = repeatedPart n ∧ 2 ≤ m ∧ m < 10^111 ∧
      (∀ p ∈ m.primeFactors, 2 ≤ m.factorization p ∧ p < q) ∧ q.Prime ∧ n % 10 = 1 ∧
      10*a m + 10 < m ∧ m ≤ 100*a m + 10 ∧ (m-10)*q = 10*a m*shift q + 1 := by
  obtain ⟨l,q,hd⟩ := Tail.split_factors hn
  have hs := (Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _)
  rw [hd, List.pairwise_append] at hs
  have hmem (p : ℕ) : p ∈ n.primeFactors ↔ p ∈ l ∨ p = q := by
    rw [Nat.primeFactors, List.mem_toFinset, ← List.mem_dedup, hd]
    simp
  have hq := (hmem q).mpr (.inr rfl)
  have hmax (p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ q := by
    rcases (hmem p).mp hp with h | rfl
    · exact hs.2.2 p h q (by simp)
    · exact le_rfl
  by_cases hb : 2 ≤ n.factorization q
  · left
    apply (repeated_last_lt hn ha hq hmax hb).trans_le
    apply Nat.pow_le_pow_right (by decide)
    interval_cases h : few n 2 <;> norm_num
  right
  have he : n.factorization q = 1 := by have := exponent_pos hn hq; omega
  have hc : n % 10 = 1 := by
    have ht := (Tail.suffix hn ha hd).2
    rw [he, shift_digit (t := 1) (by decide) (by decide)] at ht
    omega
  have hprime := Nat.prime_of_mem_primeFactors hq
  have ho : once n = {q} := by
    obtain ⟨r,hr⟩ : ∃ r, once n = {r} := by
      have h : q ∈ once n := Finset.mem_filter.mpr ⟨hq,by omega⟩
      have h' := Finset.card_pos.mpr (show (once n).Nonempty from ⟨q,h⟩)
      change (once n).card ≤ 1 at hf
      exact Finset.card_eq_one.mp (by omega)
    have h : q ∈ once n := Finset.mem_filter.mpr ⟨hq,by omega⟩
    rw [hr, Finset.mem_singleton] at h
    rwa [h]
  let m := repeatedPart n
  have hm : n = m*q := by
    have h := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
    rw [← separate n (fun p => p^(n.factorization p)), ho, Finset.prod_singleton, he, pow_one] at h
    exact h
  have hm' : 2 ≤ m := by
    by_contra! h
    interval_cases m
    · simp at hm
      omega
    · simp at hm
      exact fixed_not_prime ha (hm.symm ▸ hprime)
  have hfac : n.factorization = m.factorization + q.factorization := by
    conv => lhs; rw [hm]
    exact Nat.factorization_mul (by omega) hprime.ne_zero
  have h₂ (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ≤ m.factorization p ∧ p < q := by
    have h : p ∈ n.primeFactors := by
      rw [hm]
      rw [Nat.primeFactors_mul (by omega : m ≠ 0) hprime.ne_zero]
      exact Finset.mem_union_left _ hp
    have hpos := exponent_pos hm' hp
    have hne : p ≠ q := by
      rintro rfl
      rw [hfac, Finsupp.add_apply, hprime.factorization_self] at he
      omega
    refine ⟨?_, lt_of_le_of_ne (hmax p h) hne⟩
    have hex : 2 ≤ n.factorization p := by
      by_contra! hk
      have h' : p ∈ once n := Finset.mem_filter.mpr ⟨h,hk⟩
      rw [ho, Finset.mem_singleton] at h'
      exact hne h'
    simpa [hfac, hprime.factorization, Finsupp.single_apply, hne, hne.symm] using hex
  have heq := (last_prime_iff hm' hprime (fun p hp => (h₂ p hp).2)).mp
    (show a (m*q) = m*q by rw [← hm]; exact ha)
  have hr := prefix_range hprime heq
  exact ⟨m,q,hm,rfl,hm',(coprime_repeated_part_lt hn ha hc).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)), h₂,hprime,hc,hr.1,hr.2,heq⟩

end DecimalFixedPoint
