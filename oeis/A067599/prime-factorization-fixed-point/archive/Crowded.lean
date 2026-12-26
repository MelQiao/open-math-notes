import Count
import Length

/-!
# The effect of many distinct prime factors on the counting bound

If the crossing comes after at least 2H blocks, the exponent digits in
those blocks save a factor of 10^H in the count. Otherwise either there
are fewer than 8H+10 primes in total, or the primes up through the
crossing are below 10^23 and can be enumerated separately.
-/

namespace DecimalFixedPoint.Counting

open OeisA67599 Tail DecimalFixedPoint.Odd

variable {D X H n p b : ℕ} {s r : List ℕ}

private theorem early_value (hn : 2 ≤ n) (ha : a n = n) (ho : s.Nodup)
    (hm : ∀ q ∈ s, q ∈ n.primeFactors) (hb : ∀ q ∈ s, q < 10^b) :
    value n s < 10^(120+12*n.primeFactors.card + b*s.length) := by
  let T := s.toFinset
  let f := fun q => q^n.factorization q
  have hv : value n s = ∏ q ∈ T, f q := (List.prod_toFinset _ ho).symm
  have hT : (T.filter fun q => 2 ≤ n.factorization q) ⊆ Length.many n := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hm q (List.mem_toFinset.mp h₁),h₂⟩
  have h₁ : (∏ q ∈ T with 2 ≤ n.factorization q, f q) ≤ repeatedPart n :=
    Finset.prod_le_prod_of_subset_of_one_le' hT fun q hq _ => pow_pos
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
  let U := T.filter fun q => ¬ 2 ≤ n.factorization q
  have h₂ : (∏ q ∈ U, f q) ≤ 10^(b*s.length) := by
    have per (q) (hq : q ∈ U) : f q ≤ 10^b := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hq
      have hq' := List.mem_toFinset.mp h₁
      have := exponent_pos hn (hm _ hq')
      simp only [f,show n.factorization q = 1 by omega,pow_one]
      exact (hb q hq').le
    have hprod := Finset.prod_le_prod' per
    rw [Finset.prod_const,← pow_mul] at hprod
    have hc : U.card ≤ s.length := (Finset.card_filter_le T _).trans_eq
      (List.toFinset_card_of_nodup ho)
    exact hprod.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc))
  have hr : repeatedPart n < 10^(120+12*n.primeFactors.card) :=
    (repeated_part_lt hn ha).trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)) _))
  rw [hv,← Finset.prod_filter_mul_prod_filter_not T (fun q => 2 ≤ n.factorization q),pow_add]
  exact (Nat.mul_le_mul h₁ h₂).trans_lt (Nat.mul_lt_mul_of_pos_right hr (by positivity))

private theorem late_space (n : ℕ) (hb : ∀ q ∈ r, 10^b ≤ shift q) :
    10^(b*r.length) ≤ space n r := by
  induction r with
  | nil => simp [space]
  | cons q r ih =>
    rw [List.length_cons,Nat.mul_succ,pow_add,mul_comm]
    exact Nat.mul_le_mul ((hb q (List.mem_cons_self ..)).trans
      (Nat.le_mul_of_pos_right _ (shift_pos _))) (ih fun y hy => hb _ (List.mem_cons_of_mem q hy))

/-- If the crossing prime has b ≥ 24 digits, the suffix cannot have too
many blocks, since every one contributes at least b places. -/
theorem before_big_crossing (hn : 2 ≤ n) (ha : a n = n) (hD : n < 10^(2*D))
    (hs : n.primeFactorsList.dedup = s ++ p :: r) (hp : 10^23 ≤ p)
    (hc : space n r ≤ value n s*p^n.factorization p) :
    n.primeFactors.card < 4*(s.length+1)+10 := by
  obtain ⟨ho,hm,_⟩ := factor_data hn ha hD
  have hs' : n.primeFactorsList.dedup = (s++[p])++r := by rw [hs,List.append_assoc];rfl
  rw [hs'] at ho hm
  let b := (Nat.digits 10 p).length
  have hb : 24 ≤ b := (Nat.lt_digits_length_iff (b := 10) (k := 23) (by decide) p).mpr hp
  have ht := List.pairwise_append.mp ho
  have low : 10^(b*r.length) ≤ space n r := by
    apply late_space
    intro q hq
    have hlt : p < q := ht.2.2 p (List.mem_append_right _ (List.mem_singleton_self _)) q hq
    have hd := (Nat.digits_length_le_iff (b := 10) (k := (Nat.digits 10 q).length)
      (by decide) p).mpr (hlt.trans (lt_shift q))
    exact Nat.pow_le_pow_right (by decide) hd
  have high : value n (s++[p]) < 10^(120+12*n.primeFactors.card + b*(s.length+1)) := by
    rw [← show (s++[p]).length=s.length+1 by simp]
    apply early_value hn ha ht.1.nodup (fun q hq => hm q (List.mem_append_left _ hq))
    intro q hq
    have h := List.pairwise_append.mp ht.1
    rcases List.mem_append.mp hq with hu | hu
    · exact (h.2.2 q hu p (List.mem_singleton_self _)).trans (lt_shift p)
    · rw [List.mem_singleton.mp hu]
      exact lt_shift _
  have eq : value n (s++[p]) = value n s * p^n.factorization p := by simp [value]
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    ((low.trans hc).trans_lt (eq ▸ high))
  have hcard : n.primeFactors.card = s.length+1+r.length := by
    have ht : n.primeFactors = n.primeFactorsList.dedup.toFinset := by
      ext
      rw [List.mem_toFinset,List.mem_dedup,Nat.mem_primeFactors_iff_mem_primeFactorsList]
    rw [ht,List.toFinset_card_of_nodup (List.nodup_dedup _),hs,List.length_append,List.length_cons]
    omega
  by_contra! h
  have hdiff : s.length+1 ≤ r.length := by omega
  have hu := Nat.mul_le_mul_right (r.length-(s.length+1)) hb
  rw [Nat.mul_sub b] at hu
  have := Nat.mul_le_mul_left b hdiff
  omega

end DecimalFixedPoint.Counting
