import SharedGap
import Mathlib.Tactic.LinearCombination

/-! # A quadratic equation forced by two prefixes with the same final prime -/

namespace DecimalFixedPoint.Shared

open OeisA67599

/-- The equations before eliminating q. Here k is the positive integer a
in the difference of the two prefix products, and z, T are place ratios. -/
def Collision (M N A C r s q R S Y k z T : ℕ) : Prop :=
  0 < k ∧ Y = z*R ∧ Y = T*S ∧ 10*k*z < M ∧
  M*r = N*s+10*k*Y ∧ A*R+r = C*S+s+k*q ∧
  N*s*q = 10*q+((C*S+s)*10+1)*Y+1

variable {M N A C r s q R S Y k z T : ℕ}

private theorem equations (hr : r < R) (hN : 10 < N*s) (hq : Nat.Coprime 10 q)
    (hR : R ∣ Y) (hS : S ∣ Y) (hlt : N*s < M*r)
    (h₁ : (M*r-10)*q=((A*R+r)*10+1)*Y+1)
    (h₂ : (N*s-10)*q=((C*S+s)*10+1)*Y+1) :
    ∃ k z T, Collision M N A C r s q R S Y k z T := by
  obtain ⟨L,hL,hx,hy⟩ := offset h₁ h₂ (by omega)
  have hd : 10 ∣ L*q := by omega
  obtain ⟨k,rfl⟩ := hq.dvd_of_dvd_mul_right hd
  obtain ⟨z,hz⟩ := hR
  obtain ⟨T,hT⟩ := hS
  rw [mul_comm R] at hz
  rw [mul_comm S] at hT
  refine ⟨k,z,T,by omega,hz,hT,?_,by omega,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=R)
    rw [mul_assoc _ z,← hz]
    exact lt_of_le_of_lt (by omega : 10*k*Y ≤ M*r)
      (Nat.mul_lt_mul_of_pos_left hr (by by_contra! h; rw [show M=0 by omega,zero_mul] at hlt;omega))
  · rw [mul_assoc 10 k] at hy
    omega
  · have hu := congrArg (· * q) (Nat.sub_add_cancel hN.le)
    rw [Nat.add_mul,h₂] at hu
    omega

private theorem shift_div (h : r < q) : shift r ∣ 10*shift q :=
  dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10
    ((Nat.digits_length_le_iff (b:=10) (by decide) r).mpr (h.trans (lt_shift q)))) _

private theorem before (hr : Nat.Prime r) (hMr : ∀ p ∈ M.primeFactors, p < r)
    (hrq : r < q) : ∀ p ∈ (M*r).primeFactors, p < q := by
  intro p hp
  have hv := Nat.prime_of_mem_primeFactors hp
  rcases hv.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h|h
  · exact (hMr p (Nat.mem_primeFactors.mpr ⟨hv,h,by
      intro hzero
      rw [hzero,zero_mul] at hp
      simp at hp⟩)).trans hrq
  rw [(Nat.prime_dvd_prime_iff_eq hv hr).mp h]
  exact hrq

theorem collision (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (hq : Nat.Prime q)
    (hMr : ∀ p ∈ M.primeFactors, p < r) (hNs : ∀ p ∈ N.primeFactors, p < s)
    (hrq : r < q) (hsq : s < q) (hlt : N*s < M*r)
    (he : a (M*r*q) = M*r*q) (he' : a (N*s*q) = N*s*q) :
    ∃ k z T, Collision M N (a M) (a N) r s q (shift r) (shift s) (10*shift q) k z T := by
  have hx := (last_prime_iff (hM.trans (Nat.le_mul_of_pos_right M hr.pos))
    hq (before hr hMr hrq)).mp he
  have hy := (last_prime_iff (hN.trans (Nat.le_mul_of_pos_right N hs.pos))
    hq (before hs hNs hsq)).mp he'
  have hu := (prefix_range hq hy).1
  rw [append_prime hM hr hMr,mul_assoc 10,mul_left_comm 10] at hx
  rw [append_prime hN hs hNs,mul_assoc 10,mul_left_comm 10] at hy
  have hc : Nat.Coprime 10 q := by
    apply Nat.Coprime.coprime_dvd_right (dvd_mul_left q (N*s-10))
    rw [hy,add_comm,mul_left_comm,mul_comm 10]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  exact equations (lt_shift r) (by omega) hc (shift_div hrq) (shift_div hsq) hlt hx hy

end DecimalFixedPoint.Shared
