import ThreePrimes
import FourPrimes

/-! # The largest prime and last digit for at most four distinct prime factors -/

namespace DecimalFixedPoint
open OeisA67599 Tail

variable {n q : ℕ} {l : List ℕ}

private theorem simple_end (hn : 2 ≤ n) (ha : a n = n) (h : n.primeFactors.card ≤ 4)
    (hd : n.primeFactorsList.dedup = l ++ [q]) : n.factorization q = 1 := by
  have ⟨hs,hm,_,_,_⟩ := Counting.factor_data hn ha (lt_shift n)
  have hc : n.primeFactorsList.dedup.length ≤ 4 := by
    have he : n.primeFactorsList.dedup.toFinset=n.primeFactors := by
      ext p
      simp only [Nat.primeFactors,List.mem_toFinset,List.mem_dedup]
    rw [← List.toFinset_card_of_nodup hs.nodup,he]
    exact h
  rw [hd,List.pairwise_append] at hs
  rw [hd] at hm hc
  have hq' := hm q (by simp)
  have hq := Nat.prime_of_mem_primeFactors hq'
  have hw := exponent_pos hn hq'
  have he (p : ℕ) (hp : p ∈ l) :
      p.Prime ∧ 1 ≤ n.factorization p ∧ p < q :=
    ⟨Nat.prime_of_mem_primeFactors (hm _ (List.mem_append_left _ hp)),
     exponent_pos hn (hm _ (List.mem_append_left _ hp)),hs.2.2 _ hp q (by simp)⟩
  have hv := (suffix hn ha hd).1
  have hf : a (value n l*q^n.factorization q) = value n l*q^n.factorization q := by
    rw [← hv,ha]
  clear hm hd
  rcases l with _|⟨p,l⟩
  · simp only [value,List.map_nil,List.prod_nil,one_mul] at hf
    by_contra! hne
    exact no_perfect_power hq.two_le (by omega) hf
  obtain ⟨hp,hu,hpq⟩ := he p (by simp)
  rcases l with _|⟨r,l⟩
  · simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hf
    exact ((classify hp hq hpq hu hw).mp hf).1
  obtain ⟨hr,hv',hrq⟩ := he r (by simp)
  have hpr := (List.pairwise_cons.mp hs.1).1 r (by simp)
  rcases l with _|⟨s,l⟩
  · simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hf
    exact three_last hp hr hq hpr hrq hu hv' hw hf
  obtain ⟨hs',hz,hsq⟩ := he s (by simp)
  have hrs := (List.pairwise_cons.mp (List.pairwise_cons.mp hs.1).2).1 s (by simp)
  rcases l with _|⟨t,l⟩
  · simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      ← mul_assoc] at hf
    exact four_last hp hr hs' hq hpr hrs hsq hu hv' hz hw hf
  simp only [List.length_append,List.length_cons,List.length_nil] at hc
  omega

theorem small_support (hn : 2 ≤ n) (ha : a n = n) (h : n.primeFactors.card ≤ 4) :
    (∃ q ∈ n.primeFactors, (∀ p ∈ n.primeFactors, p ≤ q) ∧ n.factorization q = 1) ∧
      n % 10 = 1 := by
  obtain ⟨l,q,hd⟩ := split_factors hn
  have he := simple_end hn ha h hd
  have hs := (Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _)
  rw [hd,List.pairwise_append] at hs
  have hm (p : ℕ) : p ∈ n.primeFactors ↔ p ∈ l ∨ p = q := by
    rw [Nat.primeFactors,List.mem_toFinset,← List.mem_dedup,hd]
    simp
  refine ⟨⟨q,(hm q).mpr (.inr rfl),?_,he⟩,?_⟩
  · intro p hp
    rcases (hm p).mp hp with hl|rfl
    · exact hs.2.2 p hl q (by simp)
    · exact le_rfl
  · have hv := (suffix hn ha hd).2
    rw [he,shift_digit (by decide : 0<1) (by decide)] at hv
    omega

theorem five_of_digit_ne_one (hn : 2 ≤ n) (ha : a n = n) (hd : n % 10 ≠ 1) :
    5 ≤ n.primeFactors.card := by
  by_contra! h
  exact hd (small_support hn ha (by omega)).2

#print axioms small_support
#print axioms five_of_digit_ne_one

end DecimalFixedPoint
