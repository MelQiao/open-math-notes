import ShortTags

/-!
# Uniform estimates for fixed points with many distinct prime factors
-/

namespace DecimalFixedPoint

open OeisA67599 Counting

variable {X D H n : ℕ}

/-- Count fixed points with at least k distinct prime factors. -/
def manyCount (X k : ℕ) : ℕ :=
  ((Finset.range X).filter (fun n => 2 ≤ n ∧ a n = n ∧ k ≤ n.primeFactors.card)).card

/-- Count fixed points whose largest prime factor occurs more than once. -/
def repeatedLastCount (X : ℕ) : ℕ :=
  ((Finset.range X).filter (fun n => 2 ≤ n ∧ a n = n ∧
    ∃ q ∈ n.primeFactors, (∀ p ∈ n.primeFactors, p ≤ q) ∧ 2 ≤ n.factorization q)).card

namespace Counting

theorem two_encodings (hn : 2 ≤ n) (ha : a n = n) (hD : n < 10^(2*D)) (hH : H ≤ D)
    (hk : 8*H+10 ≤ n.primeFactors.card) :
    n ∈ (Finset.univ : Finset (SizedTags D (D-H))).image decodeSized ∪
      shortValues D (2*H) := by
  obtain ⟨c,s,r,hs,hM,he,hb,hR,hcap⟩ := crossing_with_prefix hn ha hD
  apply Finset.mem_union.mpr
  rcases le_or_gt (2*H) s.length with ht | ht
  · left
    have hc : c.u*10^c.w ≤ 10^(2*(D-H)) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (10:ℕ)^(2*H) by positivity)
      rw [← pow_add,show 2*(D-H)+2*H = 2*D by omega,mul_right_comm]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) ht))).trans hcap
    obtain ⟨tag,htag⟩ := encodable_at hn hD c hc
    exact Finset.mem_image.mpr ⟨tag,Finset.mem_univ _,htag⟩
  · right
    apply short_of_crossing hn ha hD c hs hM he hb hR ht
    by_contra! hp
    have hc := c.after
    rw [hR,hM,he] at hc
    have := before_big_crossing hn ha hD hs hp hc
    omega

end Counting

theorem manyCount_le (hX : X ≤ 10^(2*D)) (hH : H ≤ D) :
    manyCount X (8*H+10) ≤ 600*10^(D-H)*(D-H+1)^2*2*(2*D+1)*(16*D+1)
      + (10^23*(8*D+1))^(2*H)*(2*D+1) := by
  have h : (Finset.range X).filter (fun n =>
      2 ≤ n ∧ a n = n ∧ 8*H+10 ≤ n.primeFactors.card) ⊆
      (Finset.univ : Finset (SizedTags D (D-H))).image decodeSized ∪ shortValues D (2*H) := by
    intro n hn
    obtain ⟨hx,hn,ha,hk⟩ := Finset.mem_filter.mp hn
    exact two_encodings hn ha ((Finset.mem_range.mp hx).trans_le hX) hH hk
  apply ((Finset.card_le_card h).trans (Finset.card_union_le _ _)).trans
  apply Nat.add_le_add _ (short_bound D _)
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_univ]
  simp only [SizedTags,Fintype.card_prod,Fintype.card_fin]
  ring

theorem repeatedLastCount_le (X k : ℕ) :
    repeatedLastCount X ≤ manyCount X k + 10^(120+20*k+2*k^2) := by
  have h : (Finset.range X).filter (fun n => 2 ≤ n ∧ a n = n ∧
        ∃ q ∈ n.primeFactors, (∀ p ∈ n.primeFactors, p ≤ q) ∧ 2 ≤ n.factorization q) ⊆
      (Finset.range X).filter (fun n => 2 ≤ n ∧ a n = n ∧ k ≤ n.primeFactors.card) ∪
        Finset.range (10^(120+20*k+2*k^2)) := by
    intro n hn
    obtain ⟨hx,hn,ha,q,hq,hmax,he⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_union.mpr
    rcases le_or_gt k n.primeFactors.card with hk | hk
    · exact .inl (Finset.mem_filter.mpr ⟨hx,hn,ha,hk⟩)
    have hs : few n 2 ≤ k := (Finset.card_filter_le _ _).trans hk.le
    right
    apply Finset.mem_range.mpr
    refine (repeated_last_lt hn ha hq hmax he).trans_le (Nat.pow_le_pow_right (by decide) ?_)
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
  apply ((Finset.card_le_card h).trans (Finset.card_union_le _ _)).trans_eq
  rw [Finset.card_range]
  rfl

end DecimalFixedPoint
