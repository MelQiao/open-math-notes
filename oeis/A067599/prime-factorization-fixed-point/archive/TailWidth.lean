import JoinTail
import Mathlib.Data.Nat.Squarefree

/-!
# The quotient's width, even if its prime factors interleave with the prefix

If a coprime quotient is squarefree, it must be prime to give a fixed point.
-/

namespace DecimalFixedPoint.Progression

open OeisA67599

theorem word_width {m : ℕ} (hm : 2 ≤ m) :
    shift (a m) = ∏ p ∈ m.primeFactors, width m p := by
  have h (l : List ℕ) (x : ℕ) :
      shift ((l.flatMap fun p => [p, m.factorization p]).foldl concatenateNats x) =
      shift x * (l.map (width m)).prod := by
    induction l generalizing x with
    | nil => simp
    | cons p l ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.map_cons, List.prod_cons, ih, join_shift, width, mul_assoc]
  have h1 : m.primeFactorsList.dedup.toFinset = m.primeFactors := by
    ext
    rw [List.mem_toFinset, List.mem_dedup, Nat.mem_primeFactors_iff_mem_primeFactorsList]
  have hh := h m.primeFactorsList.dedup 0
  rw [← List.prod_toFinset _ (List.nodup_dedup _), h1, show shift 0 = 1 by rfl, one_mul] at hh
  simpa only [a, if_neg (not_lt.mpr hm), Nat.primeFactorsList_count_eq] using hh

theorem coprime_word_width {m Q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ Q) (hc : m.Coprime Q) :
    shift (a (m*Q)) = shift (a m)*shift (a Q) := by
  have hm0 : m ≠ 0 := by omega
  have hq0 : Q ≠ 0 := by omega
  rw [word_width (hm.trans (Nat.le_mul_of_pos_right m (by omega : 0 < Q))),
    word_width hm, word_width hq, Nat.primeFactors_mul hm0 hq0,
    Finset.prod_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hd := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    rw [width, width, Nat.factorization_mul hm0 hq0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have hd := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (hc.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    rw [width, width, Nat.factorization_mul hm0 hq0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd, zero_add]

theorem tail_width {m d Q : ℕ} (hd : fits m d) (he : Q = term m d)
    (hm : 2 ≤ m) (hq : 2 ≤ Q) (hw : (Nat.digits 10 Q).length = d)
    (hc : m.Coprime Q) (ha : a (m*Q) = m*Q) :
    shift (a Q) = shift Q * 10 := by
  have hj := quotient_word hd he hw
  have h := coprime_word_width hm hq hc
  rw [ha, hj, join_shift, join_shift, show shift 1 = 10 by rfl] at h
  exact (Nat.eq_of_mul_eq_mul_left (shift_pos _) h).symm

theorem tail_radical {Q : ℕ} (hq : 2 ≤ Q) (hw : shift (a Q) = shift Q * 10) :
    10^Q.primeFactors.card * (∏ p ∈ Q.primeFactors, p) < 100*Q := by
  have hh : ∏ p ∈ Q.primeFactors, 10*p < ∏ p ∈ Q.primeFactors, width Q p := by
    apply Finset.prod_lt_prod_of_nonempty _ _ (Nat.nonempty_primeFactors.mpr hq)
    · exact fun p hp => Nat.mul_pos (by decide) (Nat.prime_of_mem_primeFactors hp).pos
    · intro p hp
      have he : 10 ≤ shift (Q.factorization p) := by
        have hs := DecimalFixedPoint.Tail.shift_dvd (exponent_pos hq hp)
        exact Nat.le_of_dvd (shift_pos _) hs
      rw [mul_comm, width]
      exact (Nat.mul_lt_mul_of_pos_right (lt_shift p) (by decide : 0 < 10)).trans_le
        (Nat.mul_le_mul_left _ he)
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← word_width hq, hw] at hh
  exact hh.trans_le (by have := shift_le (by omega : 0 < Q); omega)

theorem squarefree_quotient {m d Q : ℕ} (hd : fits m d) (he : Q = term m d)
    (hm : 2 ≤ m) (hq : 2 ≤ Q) (hw : (Nat.digits 10 Q).length = d)
    (hc : m.Coprime Q) (ha : a (m*Q) = m*Q) (hs : Squarefree Q) :
    Q.Prime := by
  have h := tail_radical hq (tail_width hd he hm hq hw hc ha)
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  rw [hprod] at h
  have hlt : 10^Q.primeFactors.card < 10^2 :=
    (Nat.mul_lt_mul_right (by omega : 0 < Q)).mp h
  have hc' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hlt
  have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hq)
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : Q.primeFactors.card = 1)
  rw [hp, Finset.prod_singleton] at hprod
  exact hprod ▸ Nat.prime_of_mem_primeFactors (hp.symm ▸ Finset.mem_singleton_self p)

end DecimalFixedPoint.Progression
