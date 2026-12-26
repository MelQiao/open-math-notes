import Reduction

/-! # A negative offset in an affine description of the largest prime -/

namespace DecimalFixedPoint.LowLast

open OeisA67599

variable {M m A p R q Q K b c u T L : ℕ}

theorem offset (hm : 2 ≤ m) (hq : q.Prime)
    (hmax : ∀ r ∈ m.primeFactors, r < q) (ha : a (m*q)=m*q)
    (hc : 0<c) (hw : c*q+b=u*shift q) :
    ∃ K, 0<K ∧ b*m+c=K*shift q+10*b ∧ K*q=10*b*a m+u ∧
      10*b*c*a m+(b*K+c*u)=u*K*shift q := by
  have he := (last_prime_iff hm hq hmax).mp ha
  have h₀ := (prefix_range hq he).1
  have ht : (b*(m-10)+c)*q=(10*b*a m+u)*shift q := by
    linear_combination b*he+hw
  have hg : (shift q).Coprime q := by
    have hd : q ∣ 10*a m*shift q+1 := by rw [← he]; exact dvd_mul_left _ _
    apply Nat.Coprime.of_dvd_right hd
    rw [mul_comm (10*a m),add_comm]
    exact ((Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _)).symm
  obtain ⟨K,hK⟩ := hg.dvd_of_dvd_mul_right
    (show shift q ∣ (b*(m-10)+c)*q by rw [ht]; exact dvd_mul_left _ _)
  rw [hK,mul_assoc,mul_comm _ (shift q)] at ht
  have he' := Nat.eq_of_mul_eq_mul_left (shift_pos q) ht
  have hk : 0<K := by
    by_contra! hz
    rw [show K=0 by omega,mul_zero] at hK
    omega
  refine ⟨K,hk,?_,he',?_⟩
  · have hd := Nat.sub_add_cancel (show 10 ≤ m by omega)
    linear_combination hK - b*hd
  linear_combination K*hw - c*he'

def residue (M b c u K : ℕ) :=
  1000*b*c+10*b*c*M+b*M*K+c*(u*M-100*c)

theorem residue_pos (hb : 0<b) (hc : 0<c) : 0 < residue M b c u K := by
  unfold residue
  positivity

theorem identity (h₁ : b*(M*p)+c=K*Q+10*b)
    (h₂ : K*q=10*b*((A*R+p)*10+1)+u)
    (h₃ : c*q+b=u*Q) (hl : 100*c ≤ u*M) :
    residue M b c u K + 100*b*c*M*A*R = (u*M-100*c)*K*Q := by
  have he := Nat.sub_add_cancel hl
  unfold residue
  linear_combination M*K*h₃ - M*c*h₂ - 100*c*h₁ + c*he - K*Q*he

theorem lower (h : M*p*q=((A*R+p)*10+1)*Q*10+q*10+1)
    (hQ : 0<Q) (hw : c*q+b=u*Q) : 100*c ≤ u*M := by
  have h₁ : 100*Q < M*q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p)
    rw [mul_right_comm M q p,h]
    nlinarith only [Nat.zero_le (A*R*Q),Nat.zero_le q,Nat.zero_le Q]
  apply Nat.le_of_mul_le_mul_right _ hQ
  have ht := Nat.mul_le_mul_left c h₁.le
  rw [mul_right_comm u M Q,← hw]
  nlinarith only [ht,Nat.zero_le (b*M)]

theorem scaled (hR : 0<R) (hp : p<R)
    (hh : b*(M*p)+c=K*(T*R)+10*b) :
    K*T ≤ b*M+c := by
  apply Nat.le_of_mul_le_mul_right _ hR
  have h := Nat.mul_le_mul_left b (Nat.mul_le_mul_left M hp.le)
  have hc := Nat.le_mul_of_pos_right c hR
  rw [mul_assoc,add_mul,mul_assoc b M]
  omega

theorem bounds (hL : 0<L) (hb : b ≤ L) (hc : c ≤ L) (hu : u ≤ L)
    (hK : 0<K) (hT : 0<T) (hk : K*T ≤ b*M+c) :
    residue M b c u K ≤ (M+32)^2*L^2 ∧
    T*residue M b c u K ≤ 100*(M+32)^2*L^3 := by
  have ht : K*T ≤ (M+1)*L := by
    have := Nat.mul_le_mul_right M hb
    rw [add_mul,one_mul,mul_comm M L]
    omega
  have h₁ : 1000*b*c+10*b*c*M+c*(u*M-100*c) ≤ (1000+11*M)*L^2 := by
    have hbc : b*c ≤ L^2 := by rw [pow_two]; exact Nat.mul_le_mul hb hc
    have hcu : c*u ≤ L^2 := by rw [pow_two]; exact Nat.mul_le_mul hc hu
    have hcu' := Nat.mul_le_mul_left c (Nat.sub_le (u*M) (100*c))
    nlinarith only [hbc,Nat.mul_le_mul_right M hbc,hcu',Nat.mul_le_mul_right M hcu]
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_right M hb) ht
  have h₃ := Nat.le_mul_of_pos_right (b*M*K) hT
  have h₄ := Nat.mul_le_mul ((Nat.le_mul_of_pos_left T hK).trans ht) h₁
  unfold residue
  constructor
  · nlinarith only [h₁,h₂,h₃,Nat.zero_le (M*L^2),Nat.zero_le (L^2)]
  have h₅ := Nat.le_mul_of_pos_right (b*M*(K*T)) hL
  nlinarith only [Nat.mul_le_mul_right L h₂,h₄,h₅,Nat.zero_le (M^2*L^3),
    Nat.zero_le (M*L^3),Nat.zero_le (L^3)]

end DecimalFixedPoint.LowLast
