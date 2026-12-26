import CycleBudget
import Tail

/-! # The three remaining candidate words -/

namespace DecimalFixedPoint.Triples
open OeisA67599 Tiles

variable {n W b p q : ℕ}

private def accepts (W : ℕ) : Bool :=
  if 100≤W ∧ Nat.gcd W (Nat.factorial 31)=1 ∧
      (3≤W%10 → W%10≤2*(ends W).card) ∧
      (W%10=1 → W<200 ∧ W/10%10%2≠0 ∧ W/10%10%5≠0)
  then W==113 || W==131 || W==191 else true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem tested : (List.range 1000).all accepts := by decide +kernel

private theorem last (h : Pattern n W b) :
    ∃ q ∈ n.primeFactors, (∀ p ∈ n.primeFactors, p≤q) ∧
      n.factorization q=W%10 ∧ q%10=W/10%10 := by
  obtain ⟨l,q,he⟩ := Tail.split_factors h.hn
  have hq : q ∈ n.primeFactors := by
    rw [Nat.primeFactors,List.mem_toFinset,← List.mem_dedup,he]
    simp
  have ht := (Nat.primeFactorsList_sorted n).pairwise.sublist
    (List.dedup_sublist n.primeFactorsList)
  rw [he,List.pairwise_append] at ht
  have hmax (p : ℕ) (hp : p ∈ n.primeFactors) : p≤q := by
    rw [Nat.primeFactors,List.mem_toFinset,← List.mem_dedup,he,List.mem_append,
      List.mem_singleton] at hp
    rcases hp with hp|rfl
    · exact ht.2.2 _ hp _ List.mem_cons_self
    exact le_rfl
  have hv := h.exponent hq hmax
  have hc : (ends W).card≤3 := by
    unfold ends
    have ht := Finset.card_insert_le W ({left W,right W} : Finset ℕ)
    have ht' := Finset.card_insert_le (left W) ({right W} : Finset ℕ)
    rw [Finset.card_singleton] at ht'
    exact (Finset.card_filter_le _ _).trans (by omega)
  have hn := (Tail.suffix h.hn h.ha he).2
  obtain ⟨d,hd⟩ := dvd_mul_of_dvd_right
    (Tail.shift_dvd (Nat.prime_of_mem_primeFactors hq).pos) (Tail.code n l)
  rw [hd,shift_digit (exponent_pos h.hn hq) (by omega)] at hn
  have he' : n=W*(series 3 (b-1)*1000+1) := by
    have hb := h.hb
    rw [h.he,← show 10^3=1000 by decide,← series,show (b-1).succ=b by omega]
  rw [mul_add,mul_one,← mul_assoc] at he'
  exact ⟨q,hq,hmax,by have := exponent_pos h.hn hq;omega,by
    have := exponent_pos h.hn hq;omega⟩

theorem Pattern.options (h : Pattern n W b) : W=113 ∨ W=131 ∨ W=191 := by
  obtain ⟨q,hq,hmax,h₁,h₂⟩ := last h
  obtain ⟨hw,hl,h₃⟩ := h.leading
  have h₀ := h.hw
  have hh := hw.coprime_factorial_of_lt (by omega : 31<W)
  have he := h.exponent hq hmax
  rw [h₁] at he
  have hp := Nat.prime_of_mem_primeFactors hq
  have hq₀ := hl q hq
  have hu : W/10%10%2≠0 ∧ W/10%10%5≠0 := by
    have ht : ¬2 ∣ q := fun hd => by rcases hp.eq_one_or_self_of_dvd _ hd with h|h <;> omega
    have hs : ¬5 ∣ q := fun hd => by rcases hp.eq_one_or_self_of_dvd _ hd with h|h <;> omega
    omega
  have ha := List.all_eq_true.mp tested W (List.mem_range.mpr h.hw')
  rw [accepts,if_pos ⟨h₀,hh.gcd_eq_one,he,fun hw => ⟨h₃ hw,hu⟩⟩] at ha
  simp only [Bool.or_eq_true,beq_iff_eq,or_assoc] at ha
  exact ha

end DecimalFixedPoint.Triples
