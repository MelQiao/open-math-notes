import Weight

/-!
# A fixed point has a prime factor of multiplicity one or two

This uses the k = 3 estimate in Weight, followed by a small exhaustive
check in the kernel. The input factor list is the one in OeisA67599.a.
-/

namespace DecimalFixedPoint

open OeisA67599

namespace Cube

def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

theorem ordered_sublist {l r : List ℕ} (hl : l.Pairwise (· < ·))
    (hr : r.Pairwise (· < ·)) (hs : l ⊆ r) : l.Sublist r := by
  induction r generalizing l with
  | nil => simp [List.subset_nil.mp hs]
  | cons b r ih =>
    rw [List.pairwise_cons] at hr
    by_cases hb : b ∈ l
    · cases l with
      | nil => simp at hb
      | cons a l =>
        rw [List.pairwise_cons] at hl
        have h : a = b := by
          by_contra hh
          have hu := hl.1 b (List.mem_cons.mp hb |>.resolve_left (Ne.symm hh))
          have hv := hr.1 a (List.mem_cons.mp (hs (List.mem_cons_self ..)) |>.resolve_left hh)
          omega
        subst a
        apply List.Sublist.cons_cons
        apply ih hl.2 hr.2
        intro p hp
        exact (List.mem_cons.mp (hs (List.mem_cons_of_mem _ hp))).resolve_left
          (hl.1 p hp).ne'
    · apply List.Sublist.cons
      apply ih hl hr.2
      intro p hp
      apply (List.mem_cons.mp (hs hp)).resolve_left
      exact fun h => hb (h ▸ hp)

-- Stop when all remaining weights are at least one and the product
-- already exceeds the entire interval determined by the prefix.
def reject : List ℕ → ℕ → ℕ → Bool
  | [], m, a => m != a
  | p :: ps, m, a =>
    if a+1 ≤ m ∧ (p :: ps).all (fun q => 5 ≤ q) then true
    else reject ps m a && (List.range 9).all (fun i =>
      reject ps (m * p^(i+3)) (concatenateNats (concatenateNats a p) (i+3)))

private theorem prune {n m x : ℕ} {l : List ℕ} (hle : x + 1 ≤ m)
    (hl : ∀ p ∈ l, 5 ≤ p) (hp : ∀ p ∈ l, p.Prime)
    (he : ∀ p ∈ l, 3 ≤ n.factorization p) :
    m * (l.map (fun p => p^(n.factorization p))).prod ≠
      (l.flatMap fun p => [p,n.factorization p]).foldl concatenateNats x := by
  have hb : (l.map (width n)).prod ≤ (l.map (fun p => p^(n.factorization p))).prod := by
    apply List.prod_le_prod'
    intro p h
    have h₁ := Weight.frequent (.inr rfl) (hp p h) (he p h)
    have h₂ : p ∉ Weight.small 3 := by
      have := hl p h
      simp [Weight.small]
      omega
    simpa only [width, Weight.top, Weight.bot, if_neg h₂, mul_one] using h₁
  exact ((blocks_lt n l x).trans_le (Nat.mul_le_mul hle hb)).ne'

private theorem sound {n m x : ℕ} {l r : List ℕ} (hs : l.Sublist r)
    (hp : ∀ p ∈ l, p.Prime) (he : ∀ p ∈ l, 3 ≤ n.factorization p ∧ n.factorization p ≤ 11)
    (hc : reject r m x = true) :
    m * (l.map (fun p => p^(n.factorization p))).prod ≠
      (l.flatMap fun p => [p,n.factorization p]).foldl concatenateNats x := by
  induction hs generalizing m x with
  | slnil => simpa [reject] using hc
  | @cons l r p h ih =>
    rw [reject] at hc
    split at hc
    · rename_i ht
      refine prune ht.1 (fun q hq => ?_) hp (fun q hq => (he q hq).1)
      exact of_decide_eq_true (List.all_eq_true.mp ht.2 q ((h.cons p).subset hq))
    · rw [Bool.and_eq_true] at hc; exact ih hp he hc.1
  | @cons_cons l r p h ih =>
    rw [reject] at hc
    split at hc
    · rename_i ht
      refine prune ht.1 (fun q hq => ?_) hp (fun q hq => (he q hq).1)
      exact of_decide_eq_true (List.all_eq_true.mp ht.2 q ((h.cons_cons p).subset hq))
    · have ht := he p (List.mem_cons_self ..)
      rw [Bool.and_eq_true] at hc
      have hz := List.all_eq_true.mp hc.2 (n.factorization p - 3)
        (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel ht.1] at hz
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, List.flatMap_cons,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
        (fun q hq => he q (List.mem_cons_of_mem p hq)) hz

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked : reject primes 1 0 = true := by decide +kernel

theorem impossible {n : ℕ} (hn : 2 ≤ n) (ha : a n = n)
    (he : ∀ p ∈ n.primeFactors, 3 ≤ n.factorization p) : False := by
  have hf : few n 3 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    fun p hp => not_lt.mpr (he p hp))
  let l := n.primeFactorsList.dedup
  have hm (p : ℕ) : p ∈ l ↔ p ∈ n.primeFactors := by
    simp only [l, Nat.primeFactors, List.mem_toFinset, List.mem_dedup]
  have hb (p : ℕ) (h : p ∈ l) := Weight.three_bounds hn ha hf ((hm p).mp h) (he p ((hm p).mp h))
  have hr : l.Sublist primes := by
    have ht : l.SortedLE := List.sortedLE_iff_pairwise.mpr
      ((Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _))
    apply ordered_sublist (ht.sortedLT_of_nodup (List.nodup_dedup _)).pairwise
      (by decide +kernel : primes.Pairwise (· < ·))
    intro p hp
    have hv : ∀ q : Fin 32, q.val.Prime → q.val ∈ primes := by decide +kernel
    exact hv ⟨p, by have := (hb p hp).1; omega⟩ (Nat.prime_of_mem_primeFactors ((hm p).mp hp))
  have h := sound hr (fun p hp => Nat.prime_of_mem_primeFactors ((hm p).mp hp))
    (fun p hp => ⟨he p ((hm p).mp hp), (hb p hp).2⟩) checked
  have hf' : l.toFinset = n.primeFactors := by ext p; rw [List.mem_toFinset, hm]
  have hd : l.Nodup := List.nodup_dedup _
  rw [one_mul, ← List.prod_toFinset _ hd, hf',
    ← Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)] at h
  simp only [a, if_neg (not_lt.mpr hn), Nat.primeFactorsList_count_eq] at ha
  exact h ha.symm

end Cube

/-- No 3-full integer can be a fixed point. -/
theorem small_multiplicity {n : ℕ} (hn : 2 ≤ n) (ha : a n = n) :
    ∃ p ∈ n.primeFactors, n.factorization p = 1 ∨ n.factorization p = 2 := by
  by_contra! h
  apply Cube.impossible hn ha
  intro p hp
  have := h p hp
  have := exponent_pos hn hp
  omega

end DecimalFixedPoint
