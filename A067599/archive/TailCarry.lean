import TailPrime

/-! # Carries forced by a composite quotient ending in a single prime -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {m d Q R q X B K T : ℕ}

private theorem quotient_carries (hx : 0 < X) (hq : 1 < q) (hs : q < X)
    (hk : 0 < K) (ht : (K*X+1)*(B*q) = T*X^2+1) :
    ∃ C L : ℕ, 0 < C ∧ C < B ∧ 0 < L ∧ B*q = C*X+1 ∧
      K+C = L*X ∧ K*C+L = T := by
  have hd : X ∣ B*q-1 := by
    have h₁ : X ∣ (K*X+1)*(B*q)-1 := by
      rw [ht, Nat.add_sub_cancel, sq, ← mul_assoc]
      exact dvd_mul_left _ _
    have h₂ : X ∣ K*X*(B*q) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rw [add_mul, one_mul] at h₁
    have hB : 1 ≤ B*q := Nat.one_le_iff_ne_zero.mpr (by
      intro h
      rw [h, mul_zero] at ht
      omega)
    rw [Nat.add_sub_assoc hB] at h₁
    exact (Nat.dvd_add_right h₂).mp h₁
  obtain ⟨C, hC⟩ := hd
  have he : B*q = C*X+1 := by
    rw [mul_comm X C] at hC
    have hB : B*q ≠ 0 := by
      intro h
      rw [h, mul_zero] at ht
      omega
    omega
  have hc : 0 < C := by
    by_contra! h
    have h₁ : B*q = 1 := by rw [he, show C = 0 by omega, zero_mul]
    have h₂ : 0 < B := Nat.pos_of_mul_pos_right (by omega : 0 < B*q)
    have := Nat.le_mul_of_pos_left q h₂
    omega
  have hb : C < B := by
    apply (Nat.mul_lt_mul_right hx).mp
    exact (show C*X < B*q by omega).trans (Nat.mul_lt_mul_of_pos_left hs
      (Nat.pos_of_mul_pos_right (show 0 < B*q by omega)))
  rw [he, show (K*X+1)*(C*X+1) = (K*C*X+(K+C))*X+1 by ring,
    sq, ← mul_assoc, Nat.add_right_cancel_iff, mul_left_inj' hx.ne'] at ht
  have hd' : X ∣ K+C := (Nat.dvd_add_right (dvd_mul_left X (K*C))).mp
    (ht.symm ▸ dvd_mul_left _ _ : X ∣ K*C*X+(K+C))
  obtain ⟨L,hL⟩ := hd'
  rw [mul_comm X L] at hL
  have hl : 0 < L := by
    by_contra! h
    rw [show L = 0 by omega, zero_mul] at hL
    omega
  refine ⟨C,L,hc,hb,hl,he,hL,?_⟩
  rw [hL, ← add_mul] at ht
  exact mul_right_cancel₀ hx.ne' ht

theorem tail_carries (hd : fits m d) (he : Q = term m d)
    (hm : 2 ≤ m) (hw : (Nat.digits 10 Q).length = d)
    (ha : a (m*Q) = m*Q) (hf : Q = R*q) (hr : 2 ≤ R) (hp : q.Prime)
    (hmax : ∀ p ∈ (m*R).primeFactors, p < q) :
    ∃ K C L z : ℕ, 0 < K ∧ 0 < C ∧ C < m-10 ∧ 0 < L ∧
      R = K*shift q+1 ∧ (m-10)*q = C*shift q+1 ∧ K+C = L*shift q ∧
      K*C+L = 10*a m*10^z ∧ 10^d = shift q^2*10^z := by
  obtain ⟨K,hK⟩ := quotient_split hd he hm hw ha hf hp hmax
  rw [mul_comm] at hK
  have hk : 0 < K := by
    by_contra! h
    rw [show K = 0 by omega, zero_mul] at hK
    omega
  have hr' : R = K*shift q+1 := by omega
  have hx := hp.pos.trans (lt_shift q)
  have hl : shift q^2 < 10^(d+1) := by
    have hR : shift q < R := by
      have := Nat.le_mul_of_pos_left (shift q) hk
      omega
    calc
      _ = shift q * shift q := sq _
      _ ≤ R * (10*q) := Nat.mul_le_mul hR.le (shift_le hp.pos)
      _ = Q*10 := by rw [hf]; ring
      _ < 10^(d+1) := by
        rw [pow_succ]
        exact Nat.mul_lt_mul_of_pos_right (by simpa only [shift, hw] using lt_shift Q) (by decide)
  rw [shift, ← pow_mul] at hl
  have hu := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hl
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show (Nat.digits 10 q).length*2 ≤ d by omega)
  have hw' : 10^d = shift q^2*10^z := by rw [hz, shift, ← pow_mul, pow_add]
  have hn : (m-10)*Q = 10*a m*10^d+1 := by rw [he]; exact Nat.mul_div_cancel' hd
  have ht : (K*shift q+1)*((m-10)*q) = 10*a m*10^z*shift q^2+1 := by
    rw [← hr', mul_left_comm, ← hf, hn, hw']
    ring
  obtain ⟨C,L,hc,hb,hl',he',hs,hg⟩ := quotient_carries hx hp.one_lt (lt_shift q) hk ht
  exact ⟨K,C,L,z,hk,hc,hb,hl',hr',he',hs,hg,hw'⟩

end DecimalFixedPoint.Progression
