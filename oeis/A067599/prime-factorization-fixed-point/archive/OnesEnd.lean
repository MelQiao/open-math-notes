import OnesPrefix
import Crossing

/-! # A repunit occurring just once as the largest factor requires four primes -/

namespace DecimalFixedPoint.Ones

open OeisA67599 DecimalFixedPoint.Tail

variable {n q : ℕ}

theorem many (hn : 2 ≤ n) (ha : a n=n) (hq : q ∈ n.primeFactors)
    (hmax : ∀ p ∈ n.primeFactors, p ≤ q) (hl : 11 < q) (hw : n.factorization q=1)
    (he : 9*q+1=shift q) : 4 ≤ n.primeFactors.card := by
  have ⟨hs,hm,_,_,_⟩ := Counting.factor_data hn ha (lt_shift n)
  have hc : n.primeFactorsList.dedup.length = n.primeFactors.card := by
    have ht : n.primeFactorsList.dedup.toFinset=n.primeFactors := by
      ext p
      simp only [Nat.primeFactors,List.mem_toFinset,List.mem_dedup]
    rw [← List.toFinset_card_of_nodup hs.nodup,ht]
  obtain ⟨l,x,hd⟩ := split_factors hn
  rw [hd,List.pairwise_append] at hs
  rw [hd] at hm hc
  have hqx : q=x := by
    have hy := List.mem_dedup.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq)
    rw [hd,List.mem_append] at hy
    rcases hy with h|h
    · exact ((hmax x (hm x (by simp))).not_gt (hs.2.2 _ h x (by simp))).elim
    exact List.mem_singleton.mp h
  subst x
  have hpq := Nat.prime_of_mem_primeFactors hq
  have hl' (p : ℕ) (hp : p ∈ l) : p.Prime ∧ 1 ≤ n.factorization p ∧ p < q :=
    ⟨Nat.prime_of_mem_primeFactors (hm _ (List.mem_append_left _ hp)),
      exponent_pos hn (hm _ (List.mem_append_left _ hp)),hs.2.2 _ hp q (by simp)⟩
  obtain ⟨hv,hc'⟩ := suffix hn ha hd
  rw [hw,pow_one] at hv
  rw [hw,shift_digit (by decide : 0<1) (by decide)] at hc'
  have hf : a (value n l*q)=value n l*q := by rw [← hv,ha]
  clear hd hm
  rcases l with _|⟨p,l⟩
  · simp only [value,List.map_nil,List.prod_nil,one_mul] at hv
    omega
  obtain ⟨hp,hu,hpq'⟩ := hl' p (by simp)
  rcases l with _|⟨r,l⟩
  · simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hf
    have hmp := hp.two_le.trans (Nat.le_self_pow (by omega : n.factorization p ≠ 0) p)
    have hb (y : ℕ) (hy : y ∈ (p^(n.factorization p)).primeFactors) : y < q := by
      rw [Nat.primeFactors_pow p (by omega),hp.primeFactors] at hy
      exact (Finset.mem_singleton.mp hy).trans_lt hpq'
    obtain ⟨k,hk,ht,_⟩ := cofactor hmp hpq hb hf he
    have hbig := (long hpq hl he).trans (Nat.le_mul_of_pos_left _ hk)
    have hsmall : p^(n.factorization p) < 10000 := by
      have h₁ := (classify hp hpq hpq' hu (show 1 ≤ 1 by decide)).mp
        (by simpa only [pow_one] using hf)
      rcases h₁.2 with ⟨h,h',_⟩ | ⟨h,h',_⟩ <;> rw [h',h] <;> decide
    omega
  obtain ⟨hr,hv',hrq⟩ := hl' r (by simp)
  have hpr := (List.pairwise_cons.mp hs.1).1 r (by simp)
  rcases l with _|⟨s,l⟩
  · simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hf
    exact (three hp hr hpq hl hpr hrq hu hv' hf he).elim
  simp only [List.length_append,List.length_cons,List.length_nil] at hc
  omega

end DecimalFixedPoint.Ones
