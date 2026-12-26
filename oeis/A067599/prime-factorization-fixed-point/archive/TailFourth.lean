import TailCube

/-! # A prime factor past the fourth root detects the true last prime -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {m d Q p : ℕ}

private theorem find_last (hd : fits m d) (he : Q = term m d)
    (hm : 2 ≤ m) (hw : (Nat.digits 10 Q).length = d) (ha : a (m*Q) = m*Q)
    (hp : p ∈ Q.primeFactors) (hp' : ∀ r ∈ m.primeFactors, r < p) (ht : Q < p^4) :
    ∃ q R : ℕ, p ≤ q ∧ q.Prime ∧ Q = R*q ∧ 0 < R ∧
      ∀ r ∈ (m*R).primeFactors, r < q := by
  have hQ := (Nat.mem_primeFactors.mp hp).2.2
  have hm' : m ≠ 0 := by omega
  have hn := hm.trans (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hQ))
  obtain ⟨l,q,hL⟩ := Tail.split_factors hn
  have hmem (r : ℕ) : r ∈ (m*Q).primeFactors ↔ r ∈ l ∨ r = q := by
    rw [Nat.primeFactors, List.mem_toFinset, ← List.mem_dedup,hL]
    simp
  have hq := (hmem q).mpr (.inr rfl)
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hs := (Nat.primeFactorsList_sorted (m*Q)).pairwise.sublist (List.dedup_sublist _)
  rw [hL, List.pairwise_append] at hs
  have hmax (r : ℕ) (hr : r ∈ (m*Q).primeFactors) : r ≤ q := by
    rcases (hmem r).mp hr with h | rfl
    · exact hs.2.2 r h q (by simp)
    · exact le_rfl
  have hpq : p ≤ q := hmax p (by
    rw [Nat.primeFactors_mul hm' hQ]
    exact Finset.mem_union_right _ hp)
  have hnm : ¬ q ∣ m := fun h => hpq.not_gt (hp' q (Nat.mem_primeFactors.mpr ⟨hq',h,hm'⟩))
  have hb : (m*Q).factorization q < 4 := by
    rw [Nat.factorization_mul hm' hQ,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnm,zero_add]
    by_contra! h
    have hu := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) ((hq'.pow_dvd_iff_le_factorization hQ).mpr h)
    exact ht.not_ge ((Nat.pow_le_pow_left hpq 4).trans hu)
  have hv : (m*Q).factorization q = 1 := by
    have h₁ := (Tail.suffix hn ha hL).2
    rw [shift_digit (exponent_pos hn hq) (by omega)] at h₁
    have h₂ := quotient_word hd he hw
    change m*Q = a m*shift (concatenateNats Q 1)+(Q*10+1) at h₂
    rw [join_shift,show shift 1 = 10 by rfl, ← mul_assoc] at h₂
    omega
  obtain ⟨R,hR⟩ := (hq'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq)).resolve_left hnm
  rw [mul_comm] at hR
  have hr : 0 < R := Nat.pos_of_mul_pos_right (hR ▸ Nat.pos_of_ne_zero hQ : 0 < R*q)
  refine ⟨q,R,hpq,hq',hR,hr,?_⟩
  intro r h
  have hr' : r ∈ (m*Q).primeFactors := by
    rw [hR, ← mul_assoc, Nat.primeFactors_mul (by positivity) hq'.ne_zero]
    exact Finset.mem_union_left _ h
  refine lt_of_le_of_ne (hmax r hr') ?_
  rintro rfl
  have hpos := exponent_pos (hm.trans (Nat.le_mul_of_pos_right m hr)) h
  rw [hR, ← mul_assoc,Nat.factorization_mul (by positivity) hq'.ne_zero,
    Finsupp.add_apply,hq'.factorization_self] at hv
  omega

theorem fourth_root_test (hd : fits m d) (he : Q = term m d)
    (hm : 2 ≤ m) (hw : (Nat.digits 10 Q).length = d) (ha : a (m*Q) = m*Q)
    (hp : p ∈ Q.primeFactors) (hp' : ∀ r ∈ m.primeFactors, r < p)
    (hb : (m-10)^2 ≤ shift p) (ht : Q < p^4)
    (hnc : ∀ x : ℕ, 10*a m*10^d ≠ x^3) : Q.Prime := by
  obtain ⟨q,R,hpq,hq,hR,hr,hmax⟩ := find_last hd he hm hw ha hp hp' ht
  by_cases h : 2 ≤ R
  · have hs : shift p ≤ shift q := Nat.pow_le_pow_right (by decide)
      ((Nat.digits_length_le_iff (b := 10) (by decide) _).mpr (hpq.trans_lt (lt_shift q)))
    rcases cube_or_fourth hd he hm hw ha hR h hq hmax (hb.trans hs) with h₁ | h₁
    · exact (ht.not_ge ((Nat.pow_le_pow_left hpq 4).trans h₁)).elim
    obtain ⟨C,_,_,_,hc,_⟩ := h₁
    exact (hnc _ hc).elim
  rw [hR,show R = 1 by omega,one_mul]
  exact hq

theorem fifth_root_test (hd : fits m d) (he : Q = term m d)
    (hm : 2 ≤ m) (hw : (Nat.digits 10 Q).length = d) (ha : a (m*Q) = m*Q)
    (hp : p ∈ Q.primeFactors) (hp' : ∀ r ∈ m.primeFactors, r < p)
    (hb : m-10 ≤ shift p) (ht : Q^2 ≤ p^5) : Q.Prime := by
  have h₁ : Q < p^4 := by
    have h := (Nat.prime_of_mem_primeFactors hp).one_lt
    by_contra! h'
    have h₂ := Nat.pow_le_pow_left h' 2
    rw [← pow_mul] at h₂
    exact (Nat.pow_lt_pow_right h (by decide : 5 < 4*2)).not_ge (h₂.trans ht)
  obtain ⟨q,R,hpq,hq,hR,hr,hmax⟩ := find_last hd he hm hw ha hp hp' h₁
  by_cases h : 2 ≤ R
  · have hs : shift p ≤ shift q := Nat.pow_le_pow_right (by decide)
      ((Nat.digits_length_le_iff (b := 10) (by decide) _).mpr (hpq.trans_lt (lt_shift q)))
    exact ((fifth_power_lt hd he hm hw ha hR h hq hmax (hb.trans hs)).not_ge
      (ht.trans (Nat.pow_le_pow_left hpq 5))).elim
  rw [hR,show R = 1 by omega,one_mul]
  exact hq

end DecimalFixedPoint.Progression
