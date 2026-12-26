import OnesQuad
import LocalHeight

/-! # Bounds for the carry and the prefix before three singletons -/

namespace DecimalFixedPoint.Ones

open OeisA67599

variable {B C s r q z L Q R F T K A p u : ℕ}

theorem bounds (hr : r < R) (hr' : R ≤ 10*r) (hR : 10 ≤ R)
    (hs : s < L) (hF : 0 < F)
    (hQ : 10^19 ≤ Q) (hb : B ≤ 10^15)
    (he : Q=T*R) (hf : Q=F*L)
    (hv : K*T=9000*C*L+9000*s+900+z) (hlt : K*T < B*s) (hz : z*R=900*r+99+K) :
    90*F+9000*C < z*F ∧ z*F < 911*F+9000*(C+1) := by
  have hu : z*Q=900*T*r+99*T+K*T := by
    linear_combination z*he + T*hz
  have h₁ : 90*Q ≤ 900*T*r := by
    have := Nat.mul_le_mul_left T hr'
    nlinarith only [he,this]
  have h₂ : 900*T*r+99*T ≤ 910*Q := by
    have h₃ := Nat.mul_le_mul_left T hr.le
    have h₄ := Nat.mul_le_mul_left T hR
    nlinarith only [he,h₃,h₄,Nat.zero_le T]
  have hx : z < 910+B := by
    have h₃ := Nat.mul_le_mul_left B (hs.le.trans (hf ▸ Nat.le_mul_of_pos_left L hF : L ≤ Q))
    apply Nat.lt_of_mul_lt_mul_right (a:=Q)
    rw [add_mul]
    omega
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=L)
    rw [add_mul,mul_assoc 90,mul_assoc z,← hf]
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a:=L)
    rw [add_mul,mul_assoc 911,mul_assoc z,← hf,mul_assoc 9000,add_mul C,one_mul,mul_add]
    rw [mul_assoc 9000 C] at hv
    omega

private theorem loose (h : 3 ≤ p) (hu : 1 ≤ u)
    (hi : p^u ≤ 1000000*(p*shift u+u+1)) :
    p^(u-1) ≤ 20000000*u := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p)
  have hp := Nat.mul_le_mul_left p (shift_le hu)
  have hh := Nat.mul_le_mul_right u h
  rw [← pow_succ',Nat.sub_add_cancel hu]
  nlinarith only [hi,hp,hh,hu]

private theorem high (h : 20 ≤ u) : 20000000*u < 3^(u-1) := by
  induction u, h using Nat.le_induction with
  | base => decide
  | succ v hv ih =>
    rw [Nat.succ_sub (by omega : 1 ≤ v),pow_succ]
    omega

theorem early (hp : 3 ≤ p) (hu : 1 ≤ u)
    (lo : 1000*(p*shift u+u+1) < p^u)
    (hi : p^u ≤ 1000000*(p*shift u+u+1)) :
    2 ≤ u ∧ u < 20 ∧ p ≤ 10^7 ∧ p*shift u+u ≤ 110000000 ∧ p^u ≤ 10^15 := by
  have h₂ : 2 ≤ u := by
    by_contra! h
    rw [show u=1 by omega,shift_digit (by decide : 0 < 1) (by decide),pow_one] at lo
    omega
  have hx := loose hp hu hi
  have h₃ : u < 20 := by
    by_contra! h
    exact (high h).not_ge ((Nat.pow_le_pow_left hp _).trans hx)
  suffices p ≤ 10^7 ∧ p*shift u+u ≤ 110000000 by omega
  rcases h₂.eq_or_lt with he|he
  · rw [← he,shift_digit (by decide : 0<2) (by decide),pow_two] at hi
    have : p ≤ 10^7 := by
      by_contra! h
      have h' := Nat.mul_le_mul_left p (show 10000001 ≤ p by omega)
      omega
    rw [← he,shift_digit (by decide : 0<2) (by decide)]
    omega
  · have h₄ : p ≤ 20000 := by
      have := (Nat.pow_le_pow_right (by omega : 0 < p)
        (show 2 ≤ u-1 by omega)).trans hx
      by_contra! h
      have h' := Nat.pow_le_pow_left h.le 2
      omega
    have := Nat.mul_le_mul h₄ (shift_le hu)
    omega


theorem before_three (hB : 2 ≤ B) (hs : s.Prime) (hr : r.Prime) (hq : q.Prime)
    (hsr : s < r) (hrq : r < q) (hmax : ∀ x ∈ B.primeFactors, x < s)
    (ha : a (B*s*r*q)=B*s*r*q) :
    1000*(a B+1)<B ∧ B≤1000000*(a B+1) := by
  have hb (x : ℕ) (hx : x ∈ (B*s).primeFactors) : x < r := by
    have hxp := Nat.prime_of_mem_primeFactors hx
    rcases hxp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with h|h
    · exact (hmax _ (Nat.mem_primeFactors.mpr ⟨hxp,h,by omega⟩)).trans hsr
    exact ((Nat.prime_dvd_prime_iff_eq hxp hs).mp h).trans_lt hsr
  obtain ⟨_,_,lo,hi,_⟩ := Affine.last_two_info
    (hB.trans (Nat.le_mul_of_pos_right _ hs.pos)) hr hq hrq hb ha
  rw [append_prime hB hs hmax] at lo hi
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=s)
    have := Nat.mul_le_mul_left (a B) (lt_shift s).le
    rw [mul_assoc,add_mul,one_mul]
    omega
  · apply Nat.le_of_mul_le_mul_right _ hs.pos
    have h := Nat.mul_le_mul_left (a B) (shift_le hs.pos)
    have := hs.pos
    rw [mul_left_comm] at h
    rw [mul_assoc,add_mul,one_mul]
    omega

end DecimalFixedPoint.Ones
