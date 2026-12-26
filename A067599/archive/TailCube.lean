import TailSize

/-! # A small prefix forces a cube exception if the terminal prime is large -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {m d Q R q X K C L z : ℕ}

theorem carry_width (hx : X ≤ 10*q) (hx' : 0 < X)
    (hQ : Q = (K*X+1)*q) (hh : Q < X^2*10^z) : K < 10*10^z := by
  apply (Nat.mul_lt_mul_right (pow_pos hx' 2)).mp
  calc
    K*X^2 = K*X*X := by ring
    _ ≤ K*X*(10*q) := Nat.mul_le_mul_left _ hx
    _ < 10*Q := by
      rw [hQ,show 10*((K*X+1)*q) = K*X*(10*q)+10*q by ring]
      omega
    _ < 10*10^z*X^2 := by
      rw [show 10*10^z*X^2 = 10*(X^2*10^z) by ring]
      exact Nat.mul_lt_mul_of_pos_left hh (by decide)

theorem carry_roots (hK : K+C = L*X) (hT : X ∣ K*C+L) :
    L ≡ C^2 [MOD X] ∧ L ≡ K^2 [MOD X] := by
  have h := Nat.modEq_zero_iff_dvd.mpr hT
  have hs (a : ℕ) : (K+C)*a ≡ 0 [MOD X] := by
    rw [hK]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  constructor
  · apply Nat.ModEq.add_left_cancel' (K*C)
    rw [show K*C+C^2 = (K+C)*C by ring]
    exact h.trans (hs C).symm
  apply Nat.ModEq.add_left_cancel' (K*C)
  rw [show K*C+K^2 = (K+C)*K by ring]
  exact h.trans (hs K).symm

private theorem force_eq (hc : 0 < C) (hC : C^2 < X) (hk : K < X^2)
    (hK : K+C = L*X) (hr : L ≡ C^2 [MOD X]) : L = C^2 := by
  have h₁ : L ≤ X := by
    by_contra! h
    have h₂ := Nat.mul_le_mul_right X h
    rw [Nat.succ_mul] at h₂
    have := Nat.le_self_pow (by decide : 2 ≠ 0) C
    rw [sq] at hk
    omega
  rcases h₁.eq_or_lt with h | h
  · rw [h] at hr
    change X % X = C^2 % X at hr
    rw [Nat.mod_self,Nat.mod_eq_of_lt hC] at hr
    have := pow_pos hc 2
    omega
  exact hr.eq_of_lt_of_lt h hC

theorem cube_or_fourth (hd : fits m d) (he : Q = term m d)
    (hm : 2 ≤ m) (hw : (Nat.digits 10 Q).length = d)
    (ha : a (m*Q) = m*Q) (hf : Q = R*q) (hr : 2 ≤ R) (hp : q.Prime)
    (hmax : ∀ p ∈ (m*R).primeFactors, p < q) (hb : (m-10)^2 ≤ shift q) :
    q^4 ≤ Q ∨ ∃ C : ℕ, 0 < C ∧ C < m-10 ∧ (m-10)*q = C*shift q+1 ∧
      10*a m*10^d = (C*shift q)^3 ∧ R+C*shift q = (C*shift q)^2+1 := by
  by_cases hlq : q^4 ≤ Q
  · exact Or.inl hlq
  right
  obtain ⟨K,C,L,z,_,hc,hc',hl,hR,hB,hK,hT,hW⟩ := tail_carries hd he hm hw ha hf hr hp hmax
  have hx := hp.pos.trans (lt_shift q)
  have hh : Q < shift q^2*10^z := by rw [← hW,← hw]; exact lt_shift Q
  have hC := (Nat.pow_lt_pow_left hc' (by decide : 2 ≠ 0)).trans_le hb
  have hv := carry_width (shift_le hp.pos) hx (hf.trans (by rw [hR])) hh
  have ht : (Nat.digits 10 q).length ≤ z+1 := by
    by_contra! hn
    have hu : 10^(z+2) ≤ shift q := Nat.pow_le_pow_right (by decide)
      (show z+2 ≤ (Nat.digits 10 q).length by omega)
    rw [pow_add] at hu
    have h₁ : 2*C ≤ shift q := by
      have h₂ := Nat.pow_le_pow_left (show C+1 ≤ m-10 by omega) 2
      nlinarith
    have h₂ := Nat.le_mul_of_pos_left (shift q) hl
    norm_num at hu
    omega
  have hD : shift q ∣ K*C+L := by
    rw [hT,show 10*a m*10^z = a m*10^(z+1) by ring]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 ht) _
  have h₁ : R < q^3 := by
    apply (Nat.mul_lt_mul_right hp.pos).mp
    rw [← hf, ← pow_succ]
    exact lt_of_not_ge hlq
  have hk : K < shift q^2 := by
    apply (Nat.mul_lt_mul_right hx).mp
    rw [← pow_succ]
    exact (show K*shift q < R by omega).trans
      (h₁.trans (Nat.pow_lt_pow_left (lt_shift q) (by decide)))
  have hL := force_eq hc hC hk hK (carry_roots hK hD).1
  rw [hL] at hK hT
  refine ⟨C,hc,hc',hB,?_,?_⟩
  · rw [hW,mul_comm (shift q^2) (10^z), ← mul_assoc, ← hT]
    calc
      (K*C+C^2)*shift q^2 = (K+C)*C*shift q^2 := by ring
      _ = _ := by rw [hK]; ring
  rw [hR, show K*shift q+1+C*shift q = (K+C)*shift q+1 by ring,hK]
  ring

end DecimalFixedPoint.Progression
