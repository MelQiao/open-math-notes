import TailSigns

/-! # Below three times the last width, recover the small root directly -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {m d Q R q X K C L z : ℕ}

private theorem short_carry (hx : 1 < X) (hs : 10*(10*10^z) ≤ X)
    (hc : C < X) (hl : 0 < L) (hK : K+C = L*X) (hk : K < 10*10^z)
    (hq : C < q) (hQ : (K*X+1)*q < X^2*10^z) : L = 1 ∧ 4*K < 10*10^z := by
  have hL : L = 1 := by
    by_contra h
    have := Nat.mul_le_mul_right X (by omega : 2 ≤ L)
    omega
  rw [hL, one_mul] at hK
  refine ⟨hL,?_⟩
  have h₁ : K*q < X*10^z := by
    apply (Nat.mul_lt_mul_left (by omega : 0 < X)).mp
    rw [show X*(K*q)=K*X*q by ring,show X*(X*10^z)=X^2*10^z by ring]
    rw [add_mul,one_mul] at hQ
    omega
  have h₂ := Nat.mul_le_mul_left K (show X ≤ 2*q by omega)
  rw [show K*(2*q)=2*(K*q) by ring] at h₂
  apply (Nat.mul_lt_mul_right (by omega : 0 < X)).mp
  rw [mul_assoc, mul_assoc 10, mul_comm (10^z) X]
  have := Nat.mul_pos (show 0 < X by omega) (pow_pos (by decide : 0 < 10) z)
  omega

theorem forced_root (hd : fits m d) (he : Q = term m d)
    (hm : 2 ≤ m) (hw : (Nat.digits 10 Q).length = d)
    (ha : a (m*Q) = m*Q) (hf : Q = R*q) (hr : 2 ≤ R) (hp : q.Prime)
    (hmax : ∀ p ∈ (m*R).primeFactors, p < q) (hb : m-10 ≤ shift q)
    (ht : 100*10^d ≤ (shift q)^3) :
    ∃ z K : ℕ, 10^d = shift q^2*10^z ∧ 1 < K ∧ 4*K < 10*10^z ∧
      1 ≡ K^2 [MOD 10*10^z] ∧ R = K*shift q+1 ∧
      (m-10)*q+K*shift q = shift q^2+1 ∧
      a m*(10*10^z)+K^2 = K*shift q+1 := by
  obtain ⟨K,C,L,z,_,_,hc,hl,hR,hB,hK,hT,hW⟩ := tail_carries hd he hm hw ha hf hr hp hmax
  have hx := hp.one_lt.trans (lt_shift q)
  have hv := carry_square hx (lt_shift q) hb hc hl hB hK
    (hT.symm ▸ (by exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 2 ∣ 10) _) _ : 2 ∣ 10*a m*10^z))
  have hs : 10*(10*10^z) ≤ shift q := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (shift_pos q) 2)
    rw [hW, show 100*(shift q^2*10^z)=shift q^2*(10*(10*10^z)) by ring,pow_succ _ 2] at ht
    exact ht
  have hq : C < q := by
    apply (Nat.mul_lt_mul_right (shift_pos q)).mp
    rw [mul_comm q]
    exact (show C*shift q < (m-10)*q by omega).trans_le (Nat.mul_le_mul_right _ hb)
  have hh : Q < shift q^2*10^z := by rw [← hW,← hw]; exact lt_shift Q
  have hu : Q = (K*shift q+1)*q := by rw [hf,hR]
  have hk := carry_width (shift_le hp.pos) (shift_pos q) hu hh
  rw [hu] at hh
  obtain ⟨rfl,hs'⟩ := short_carry hx hs (hc.trans_le hb) hl hK hk hq hh
  rw [one_mul] at hK
  have h₁ : 1 < K := by
    by_contra! h
    exact (hx.trans hv).not_ge (by simpa only [one_pow] using Nat.pow_le_pow_left h 2)
  have h₂ : 10*10^z ∣ shift q := by
    have hd' : 10*10^z ≤ shift q := by omega
    rw [mul_comm 10,← pow_succ] at hd' ⊢
    exact Nat.pow_dvd_pow 10 ((Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp hd')
  have h₃ : 10*10^z ∣ K*C+1 := by
    rw [hT,show 10*a m*10^z = (10*10^z)*a m by ring]
    exact dvd_mul_right _ _
  have h₄ : 1 ≡ K^2 [MOD 10*10^z] := by
    apply Nat.ModEq.add_left_cancel' (K*C)
    rw [show K*C+K^2 = (K+C)*K by ring,hK]
    exact (Nat.modEq_zero_iff_dvd.mpr h₃).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h₂ _)).symm
  refine ⟨z,K,hW,h₁,hs',h₄,hR,?_,?_⟩
  · rw [hB,show C*shift q+1+K*shift q=(K+C)*shift q+1 by ring,hK,sq]
  rw [show a m*(10*10^z)=10*a m*10^z by ring,← hT,
    show K*C+1+K^2 = K*(K+C)+1 by ring,hK]

end DecimalFixedPoint.Progression
