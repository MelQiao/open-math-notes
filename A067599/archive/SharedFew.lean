import SharedCut
import SmallSupport

/-! # At most two fixed points with at most three different prime factors
can share a given final prime of at least 92 decimal digits. -/

namespace DecimalFixedPoint.Shared

open OeisA67599 Tail

def Few (q n : ℕ) : Prop :=
  2 ≤ n ∧ a n=n ∧ n.primeFactors.card ≤ 3 ∧
    q ∈ n.primeFactors ∧ ∀ p ∈ n.primeFactors, p ≤ q

variable {n q : ℕ}

private theorem reduce (h : Few q n) : ∃ m : ℕ, n=m*q ∧ Limited m q := by
  obtain ⟨hn,ha,hc,hmem,hmax⟩ := h
  obtain ⟨⟨x,hx,hx',hw⟩,_⟩ := small_support hn ha (by omega)
  have he : x=q := le_antisymm (hmax x hx) (hx' q hmem)
  subst x
  obtain ⟨l,y,hd⟩ := split_factors hn
  obtain ⟨hs,hm,_,_,_⟩ := Counting.factor_data hn ha (lt_shift n)
  have hlen : n.primeFactorsList.dedup.length ≤ 3 := by
    have he : n.primeFactorsList.dedup.toFinset=n.primeFactors := by
      ext p
      simp only [Nat.primeFactors,List.mem_toFinset,List.mem_dedup]
    rw [← List.toFinset_card_of_nodup hs.nodup,he]
    exact hc
  rw [hd,List.pairwise_append] at hs
  rw [hd] at hm hlen
  have hy : y=q := by
    refine le_antisymm (hmax y (hm y (by simp))) ?_
    have hv : q ∈ n.primeFactorsList.dedup :=
      List.mem_dedup.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hmem)
    rw [hd,List.mem_append,List.mem_singleton] at hv
    exact hv.elim (fun h => (hs.2.2 _ h y (by simp)).le) (fun h => h.le)
  subst y
  have hq := Nat.prime_of_mem_primeFactors hmem
  have hu (p : ℕ) (hp : p ∈ l) : p.Prime ∧ 1 ≤ n.factorization p ∧ p < q :=
    ⟨Nat.prime_of_mem_primeFactors (hm _ (List.mem_append_left _ hp)),
      exponent_pos hn (hm _ (List.mem_append_left _ hp)),hs.2.2 _ hp q (by simp)⟩
  have hv := (suffix hn ha hd).1
  rw [hw,pow_one] at hv
  have hg : a (value n l*q)=value n l*q := by rw [← hv,ha]
  have hlo : 2 ≤ value n l := by
    by_contra! hl
    have h₁ : value n l ≠ 0 := by intro hl';rw [hl',zero_mul] at hv;omega
    rw [show value n l=1 by omega,one_mul] at hg
    exact fixed_not_prime hg hq
  have hbefore (p : ℕ) (hp : p ∈ (value n l).primeFactors) : p < q := by
    have hdv := Nat.dvd_of_mem_primeFactors hp
    have hpm : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        by conv_rhs => rw [hv]
           exact dvd_mul_of_dvd_left hdv _,by omega⟩
    have hlt := hmax p hpm
    by_contra! hge
    have : p=q := le_antisymm hlt hge
    subst p
    have hf := congrArg (fun m : ℕ => m.factorization q) hv
    simp only [Nat.factorization_mul (by omega : value n l ≠ 0) hq.ne_zero,
      Finsupp.add_apply,hq.factorization,Finsupp.single_eq_same] at hf
    have hpos := exponent_pos hlo hp
    omega
  refine ⟨_,hv,hlo,hbefore,hg,?_⟩
  clear hm hd
  rcases l with _|⟨p,l⟩
  · simp [value]
  obtain ⟨hp,hep,hpq⟩ := hu p (by simp)
  rcases l with _|⟨r,l⟩
  · simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hg ⊢
    left
    rcases ((classify hp hq hpq hep (by decide : 1 ≤ 1)).mp
      (by simpa only [pow_one] using hg)).2 with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩ <;>
        rw [h₂,h₁] <;> decide
  obtain ⟨hr,her,hrq⟩ := hu r (by simp)
  have hpr := (List.pairwise_cons.mp hs.1).1 r (by simp)
  rcases l with _|⟨s,l⟩
  · simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hg ⊢
    by_cases h : n.factorization r=1
    · rw [h,pow_one] at hg ⊢
      have hu' := (Triple.first_power hp hr hq hpr hrq hep hg).2.2.2.2.2
      refine Or.inr ⟨p,_,r,hp,hep,hu',⟨hp.two_le.trans (Nat.le_self_pow (by omega : n.factorization p ≠ 0) _),
        hr,?_,hrq,hg⟩,rfl⟩
      intro x hx
      have hpx := Nat.prime_of_mem_primeFactors hx
      rw [(Nat.prime_dvd_prime_iff_eq hpx hp).mp
        (hpx.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hx))]
      exact hpr
    exact Or.inl (three_prefix_lt hp hr hq hpr hrq hep (by omega) hg)
  simp only [List.length_append,List.length_cons,List.length_nil] at hlen
  omega

/-- No strictly decreasing triple of fixed points with the same large
last prime and at most three distinct prime factors each. -/
theorem at_most_two {n₁ n₂ n₃ : ℕ} (hq : 10^91 ≤ q)
    (h₁ : Few q n₁) (h₂ : Few q n₂) (h₃ : Few q n₃)
    (h₁₂ : n₂ < n₁) (h₂₃ : n₃ < n₂) : False := by
  have hp := Nat.prime_of_mem_primeFactors h₁.2.2.2.1
  obtain ⟨m₁,rfl,hm₁⟩ := reduce h₁
  obtain ⟨m₂,rfl,hm₂⟩ := reduce h₂
  obtain ⟨m₃,rfl,hm₃⟩ := reduce h₃
  exact no_three hm₁ hm₂ hm₃ hp hq (Nat.lt_of_mul_lt_mul_right h₁₂)
    (Nat.lt_of_mul_lt_mul_right h₂₃)

#print axioms line_of_fixed
#print axioms at_most_two

end DecimalFixedPoint.Shared
