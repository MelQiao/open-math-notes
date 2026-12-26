import Triple
import Mathlib.Algebra.BigOperators.Associated

/-!
# Few primes of multiplicity one

With at most three singleton primes, every repeated prime is below 10^15.
Remove up to two singleton primes from the top. When two are removed, at
most one earlier singleton is left, and its cube is bounded by n.
-/

namespace DecimalFixedPoint.Sparse

open OeisA67599 Length

variable {n m q r H : ℕ} {S : Finset ℕ}

private theorem pieces (hn : 2 ≤ n) :
    n = repeatedPart n * ∏ p ∈ once n, p := by
  calc
    n = ∏ p ∈ n.primeFactors, p^n.factorization p :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ = _ := by
      rw [← separate]
      apply congrArg (repeatedPart n * ·)
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
      rw [show n.factorization p = 1 by have := exponent_pos hn hm;omega,pow_one]

private theorem earlier (hn : 2 ≤ n) (ha : a n = n) (hs : few n 2 ≤ 3)
    (hS : S ⊆ once n) (hr : 10^15 ≤ r) (h : ∀ p ∈ S, p < r) :
    ∀ p ∈ (repeatedPart n * ∏ u ∈ S, u).primeFactors, p < r := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with hd | hd
  · unfold repeatedPart at hd
    obtain ⟨u,hu,hpu⟩ := ((Nat.prime_iff.mp hpr).dvd_finsetProd_iff _).mp hd
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hu
    have hu' := Nat.prime_of_mem_primeFactors hm
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hpr hu').mp (hpr.dvd_of_dvd_pow hpu)
    have h₁ := (repeated_bound hn ha hm he).1
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 100) hs
    omega
  · obtain ⟨u,hu,hpu⟩ := ((Nat.prime_iff.mp hpr).dvd_finsetProd_iff _).mp hd
    have hu' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hS hu)).1
    exact ((Nat.prime_dvd_prime_iff_eq hpr hu').mp hpu).trans_lt (h _ hu)

private theorem bounded (hn : 2 ≤ n) (ha : a n = n) (hs : few n 2 ≤ 3)
    (hS : S ⊆ once n) (h : ∀ p ∈ S, p < 10^15) :
    repeatedPart n * ∏ u ∈ S, u < 10^201 := by
  have h₁ := (repeated_part_lt hn ha).trans_le (Nat.pow_le_pow_right
    (by decide : 0 < 10) (by omega : 120+12*few n 2 ≤ 156))
  have h₂ := (Finset.prod_le_pow_card S (fun p => p) (10^15) (fun p hp => (h p hp).le)).trans
    (Nat.pow_le_pow_right (by decide) ((Finset.card_le_card hS).trans hs))
  exact (Nat.mul_le_mul_left _ h₂).trans_lt
    (Nat.mul_lt_mul_of_pos_right h₁ (by decide : 0 < (10^15)^3))

private theorem erase_top (hS : S.Nonempty) :
    ∃ p ∈ S, ∀ u ∈ S.erase p, u < p := by
  obtain ⟨p,hp,hh⟩ := Finset.exists_max_image S id hS
  refine ⟨p,hp,fun u hu => ?_⟩
  obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
  exact lt_of_le_of_ne (hh u hu) hne

private theorem not_two (hr : r.Prime) (hq : q.Prime) (hlt : r < q)
    (ha : a (r*q) = r*q) : False := by
  have he := encode_pair hr hq hlt (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
  rw [pow_one,pow_one] at he
  change a (r*q) = ((r*10+1)*shift q+q)*10+1 at he
  have h := Nat.mul_le_mul (show r ≤ r*10+1 by omega) (lt_shift q).le
  omega

/-- Either the number is bounded, or its last one or two blocks have
exponent one with a controlled prefix. The parameter H may be one when
there are at most two singleton primes. -/
theorem split (hn : 2 ≤ n) (ha : a n = n) (hs : few n 2 ≤ 3) (hH : 0 < H)
    (hc : few n 2 = 3 → n ≤ H^3) :
    n < 10^201 ∨
    (∃ m q : ℕ, n = m*q ∧ 2 ≤ m ∧ m < 10^201 ∧ q.Prime ∧
      (m-10)*q = 10*a m*shift q+1) ∨
    (∃ m r q : ℕ, n = m*r*q ∧ 2 ≤ m ∧ m < 10^156*H ∧ r.Prime ∧ q.Prime ∧ r < q ∧
      (m*r-10)*(m*q-100*shift q) = Triple.target m (shift r) (shift q)) := by
  have hh := pieces hn
  by_cases hq' : ∀ u ∈ once n, u < 10^15
  · exact Or.inl (hh.trans_lt (bounded hn ha hs (by exact Finset.Subset.refl _) hq'))
  push Not at hq'
  obtain ⟨u,hu,hbig⟩ := hq'
  obtain ⟨q,hq,hmax⟩ := erase_top (show (once n).Nonempty from ⟨u,hu⟩)
  have hpq := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hq15 : 10^15 ≤ q := by
    by_cases h : u = q
    · exact h ▸ hbig
    · exact hbig.trans (hmax _ (Finset.mem_erase.mpr ⟨h,hu⟩)).le
  let T := (once n).erase q
  have hT : T ⊆ once n := Finset.erase_subset _ _
  rw [← Finset.prod_erase_mul _ (fun p => p) hq,← mul_assoc] at hh
  right
  by_cases hr' : ∀ u ∈ T, u < 10^15
  · left
    let m := repeatedPart n * ∏ p ∈ T, p
    have hm : 2 ≤ m := by
      change n = m*q at hh
      by_contra! h
      interval_cases m
      · rw [zero_mul] at hh
        omega
      · rw [one_mul] at hh
        exact fixed_not_prime ha (hh.symm ▸ hpq)
    refine ⟨m,q,hh,hm,bounded hn ha hs hT hr',hpq,?_⟩
    exact (last_prime_iff hm hpq (earlier hn ha hs hT hq15 hmax)).mp (by rw [← hh];exact ha)
  right
  push Not at hr'
  obtain ⟨v,hv,hvbig⟩ := hr'
  obtain ⟨r,hr,hmax'⟩ := erase_top (show T.Nonempty from ⟨v,hv⟩)
  have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hT hr)).1
  have hr15 : 10^15 ≤ r := by
    by_cases h : v = r
    · exact h ▸ hvbig
    · exact hvbig.trans (hmax' _ (Finset.mem_erase.mpr ⟨h,hv⟩)).le
  let U := T.erase r
  have hU : U ⊆ once n := (Finset.erase_subset _ _).trans hT
  let m := repeatedPart n * ∏ u ∈ U, u
  change n = (repeatedPart n * ∏ u ∈ T, u) * q at hh
  rw [← Finset.prod_erase_mul _ (fun p => p) hr,← mul_assoc] at hh
  change n = m*r*q at hh
  have hlt := hmax r hr
  have hm : 2 ≤ m := by
    by_contra! h
    interval_cases m
    · rw [zero_mul,zero_mul] at hh
      omega
    · rw [one_mul] at hh
      exact not_two hpr hpq hlt (by rwa [← hh])
  have hrem : ∏ p ∈ U, p ≤ H := by
    have hcard : U.card = few n 2 - 1 - 1 := by
      rw [Finset.card_erase_of_mem hr,Finset.card_erase_of_mem hq]
      rfl
    by_cases hu : U.Nonempty
    · have hpos := Finset.card_pos.mpr hu
      obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
      rw [hp,Finset.prod_singleton]
      have hp' : p ∈ U := by rw [hp];simp
      have h₁ := hmax' _ hp'
      have h₂ : p ≤ m := by
        change p ≤ repeatedPart n * ∏ u ∈ U, u
        have hpos' : 0 < repeatedPart n := Finset.prod_pos (fun u hu =>
          pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hu).1).pos _)
        rw [hp,Finset.prod_singleton]
        exact Nat.le_mul_of_pos_left _ hpos'
      apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
      refine le_trans ?_ (hc (by omega))
      rw [hh,pow_succ,pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul h₂ h₁.le) (h₁.trans hlt).le
    rw [Finset.not_nonempty_iff_eq_empty.mp hu,Finset.prod_empty]
    exact hH
  have hsize : m < 10^156*H := by
    have h₁ := (repeated_part_lt hn ha).trans_le (Nat.pow_le_pow_right
      (by decide : 0 < 10) (by omega : 120+12*few n 2 ≤ 156))
    exact (Nat.mul_le_mul_left _ hrem).trans_lt (Nat.mul_lt_mul_of_pos_right h₁ hH)
  refine ⟨m,r,q,hh,hm,hsize,hpr,hpq,hlt,?_⟩
  exact (Triple.two_last_iff hm hpr hpq hlt (earlier hn ha hs hU hr15 hmax')).mp (by rwa [← hh])

end DecimalFixedPoint.Sparse
