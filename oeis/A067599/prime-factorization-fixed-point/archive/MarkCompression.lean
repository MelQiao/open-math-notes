import MarkCost

/-! # Compressing an arbitrary collection of quiet decimal intervals -/

namespace DecimalFixedPoint.Marks

open OeisA67599 Length Finset

variable {n q k : ℕ} {G : Finset Gap} {u : ℕ → ℕ}

private theorem full (hn : 2 ≤ n) (ha : a n = n) :
    len n ≤ 120+12*few n 2+∑ p ∈ once n, len p := by
  apply (Nat.digits_length_le_iff (b:=10) (by decide) n).mpr
  have h : (∏ p ∈ once n, p) ≤ 10^(∑ p ∈ once n, len p) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' (fun p _ => (lt_shift p).le)
  rw [pow_add]
  exact lt_of_le_of_lt ((factor_once hn).le.trans (Nat.mul_le_mul_left _ h))
    (Nat.mul_lt_mul_of_pos_right (repeated_part_lt hn ha) (by positivity))

private theorem affordable (hn : 2 ≤ n) (ha : a n = n) (hl : Layout n (once n) u)
    (hc : Quiet n G) (hq : q ∈ n.primeFactors) (hk : k ≤ len q)
    {m : ℕ} (hw : n = (m*shift q+q)*shift (n.factorization q)+n.factorization q) :
    k ≤ 120+14*(kept n G).card + ∑ g ∈ G with cost (once n) u g < k, cost (once n) u g := by
  have h1 := inside hn ha
  have h2 := hc.count_le
  by_cases he : 2 ≤ n.factorization q
  · have hq' : q < 10^(9+2*few n 2) := by
      have h := (repeated_bound hn ha hq he).1
      rw [pow_add, pow_mul]
      exact h.trans_le (Nat.mul_le_mul_right _ (by decide : 250000000 ≤ 10^9))
    have hq'' : len q ≤ 9 + 2*few n 2 :=
      (Nat.digits_length_le_iff (b:=10) (by decide) q).mpr hq'
    omega
  have hv : n.factorization q = 1 := by have := exponent_pos hn hq;omega
  rw [hv,shift_digit (by decide : 0 < 1) (by decide)] at hw
  have hq' : q ∈ once n := mem_filter.mpr ⟨hq,lt_of_not_ge he⟩
  have het : (n:ℤ) ≡ 10*(q:ℤ)+1 [ZMOD (10:ℤ)^(k+1)] := by
    symm
    apply Int.modEq_iff_dvd.mpr
    apply (pow_dvd_pow (10:ℤ) (show k+1 ≤ (Nat.digits 10 q).length+1 by
      exact Nat.add_le_add_right hk 1)).trans
    refine ⟨(m : ℤ),?_⟩
    rw [hw,shift]
    push_cast
    ring
  have hb : k+1 < size n k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    ((product_lower hn ha hq' k het).trans_lt (upper hn ha (by omega) k))
  have ht := hl.short hc k
  unfold size at hb
  change _ ≤ few n 2 + _ at ht
  omega

/-- Delete the indicated stretches of unmarked pairs. Overlap is allowed. -/
theorem compress (hn : 2 ≤ n) (ha : a n = n) (hc : Quiet n G) :
    (Nat.digits 10 n).length ≤ (120+14*(kept n G).card)*2^G.card := by
  obtain ⟨u,hl⟩ := layout hn ha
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
  have hw := (Tail.suffix hn ha hd).2
  apply le_trans _ (sorted_costs G (cost (once n) u) _ (fun g hg =>
    affordable hn ha hl hc hq (hl.ceiling hc hmax g hg) hw))
  have h₁ := inside hn ha
  have h₂ := hc.count_le
  have h₃ := full hn ha
  have h₄ := hl.all_costs (G:=G)
  change _ ≤ few n 2 + _ at h₄
  change len n ≤ _
  omega

end DecimalFixedPoint.Marks
