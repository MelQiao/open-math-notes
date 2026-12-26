import TailWidth

/-! # A dominant prime divisor of a quotient cannot hide in a longer factorization -/

namespace DecimalFixedPoint.Progression

open OeisA67599

private theorem term_positive {m d : ℕ} (hd : fits m d) : 0 < term m d := by
  apply Nat.pos_of_mul_pos_left (a := m-10)
  rw [show (m-10)*term m d = 10*a m*10^d+1 from Nat.mul_div_cancel' hd]
  omega

theorem quotient_split {m d Q K q : ℕ} (hd : fits m d) (he : Q = term m d)
    (hm : 2 ≤ m) (hw : (Nat.digits 10 Q).length = d)
    (ha : a (m*Q) = m*Q) (hf : Q = K*q) (hp : q.Prime)
    (hmax : ∀ p ∈ (m*K).primeFactors, p < q) :
    shift q ∣ K-1 := by
  have hj := quotient_word hd he hw
  have hQ : 0 < Q := he.symm ▸ term_positive hd
  have hk : 0 < K := Nat.pos_of_mul_pos_right (hf ▸ hQ : 0 < K*q)
  have hq : q ≤ Q := by rw [hf]; exact Nat.le_mul_of_pos_left _ hk
  have hw' : shift q ∣ shift Q := by
    apply Nat.pow_dvd_pow
    exact (Nat.digits_length_le_iff (b := 10) (by decide) q).mpr (hq.trans_lt (lt_shift Q))
  have hcop : q.Coprime (shift q) :=
    ((coprime_word hd).symm.of_dvd_left (by rw [← he, hf]; exact dvd_mul_left _ _)
      |>.of_dvd_right (dvd_mul_right 10 (a m))).pow_right _
  have hfn : a ((m*K)*q) = m*Q := by rw [mul_assoc, ← hf]; exact ha
  rw [append_prime (hm.trans (Nat.le_mul_of_pos_right m hk)) hp hmax] at hfn
  rw [hj] at hfn
  change (a (m*K)*shift q+q)*10+1 =
    a m * shift (concatenateNats Q 1) + (Q*10+1) at hfn
  rw [join_shift, show shift 1 = 10 by rfl, ← mul_assoc] at hfn
  have h1 : shift q ∣ a m*shift Q := dvd_mul_of_dvd_right hw' _
  have h2 := dvd_mul_left (shift q) (a (m*K))
  apply hcop.symm.dvd_of_dvd_mul_right
  rw [Nat.sub_mul, one_mul, ← hf,
    show Q-q = a (m*K)*shift q - a m*shift Q by omega]
  exact Nat.dvd_sub h2 h1

theorem dominant_prime {m d Q q : ℕ} (hd : fits m d) (he : Q = term m d)
    (hm : 2 ≤ m) (hw : (Nat.digits 10 Q).length = d)
    (ha : a (m*Q) = m*Q) (hp : q.Prime) (hf : q ∣ Q)
    (hmax : ∀ p ∈ m.primeFactors, p < q) (hbig : Q < q^2) : Q = q := by
  obtain ⟨K, hK⟩ := hf
  rw [mul_comm] at hK
  have hQ : 0 < Q := he.symm ▸ term_positive hd
  have hk : 0 < K := Nat.pos_of_mul_pos_right (hK ▸ hQ : 0 < K*q)
  have hl : K < q := (Nat.mul_lt_mul_right hp.pos).mp (by rw [← hK, ← sq]; exact hbig)
  have h := quotient_split hd he hm hw ha hK hp (by
    intro p hh
    rw [Nat.primeFactors_mul (by omega : m ≠ 0) hk.ne', Finset.mem_union] at hh
    exact hh.elim (hmax p) (fun h => (Nat.le_of_mem_primeFactors h).trans_lt hl))
  have hz := Nat.eq_zero_of_dvd_of_lt h
    ((Nat.sub_le K 1).trans_lt (hl.trans (lt_shift q)))
  rw [hK, show K = 1 by omega, one_mul]

end DecimalFixedPoint.Progression
