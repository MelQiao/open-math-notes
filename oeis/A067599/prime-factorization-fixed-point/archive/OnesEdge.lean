import OnesInside
import BlockSpan

/-! # Accounting for the two ends of the cofactor encoding -/

namespace DecimalFixedPoint.Ones

open OeisA67599 BlockSpan Tiles

variable {m p q t l K i j : ℕ}

def exponentPlaces (t l : ℕ) := (Nat.digits 10 (4*(l+t))).length

def edge (t l : ℕ) := l+((l+4+Nat.sqrt ((l+4)^2+8*(l+2)*t))/2)+exponentPlaces t l

theorem solve_square (h : j^2 ≤ 2*(l+2)*t+(l+4)*j) :
    j≤(l+4+Nat.sqrt ((l+4)^2+8*(l+2)*t))/2 := by
  by_contra! hh
  have h₀ : l+4 ≤ 2*j := by omega
  have h₁ := Nat.sqrt_lt'.mp
    (show Nat.sqrt ((l+4)^2+8*(l+2)*t)<2*j-(l+4) by omega)
  nlinarith only [h,h₁,congrArg (fun x : ℕ => x^2) (Nat.sub_add_cancel h₀),
    congrArg (fun x : ℕ => x*(l+4)) (Nat.sub_add_cancel h₀)]

theorem exponent (hm : 2 ≤ m) (hp : p ∈ m.primeFactors) (h₀ : m < 10^(l+t)) :
    (Nat.digits 10 (m.factorization p)).length ≤ exponentPlaces t l := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd := (hp'.pow_dvd_iff_le_factorization (by omega : m≠0)).mpr
    (le_refl (m.factorization p))
  have h₁ := ((Nat.pow_le_pow_left hp'.two_le _).trans
    (Nat.le_of_dvd (by omega) hd)).trans_lt h₀
  have h₂ := h₁.trans_le (Nat.pow_le_pow_left (by decide : 10≤2^4) (l+t))
  rw [← pow_mul] at h₂
  have h₃ := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h₂
  exact (Nat.digits_length_le_iff (b:=10) (by decide) _).mpr
    (h₃.trans (lt_shift _))

theorem edge_bound (hk : 0<K) (hk' : K<10^l) (hm : 2 ≤ m)
    (hp : p ∈ m.primeFactors) (h₀ : m=K*10^t+1)
    (he : 90*a m+(K+9)=K*10^t)
    (hi : (Nat.digits 10 p).length≤t) : size m p ≤ edge t l := by
  have h₁ := solve_square (square hk hk' hm hp h₀ he hi)
  have h₂ := exponent hm hp (scale hk hk' h₀ he).1
  unfold size edge
  omega

theorem fits (hk : 0<K) (ht : 2≤t) (he : 90*a m+(K+9)=K*10^t) :
    10^(t-1) ≤ a m*10^edge t l := by
  have h₁ : 10^t=10^(t-1)*10 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [h₁,← mul_assoc] at he
  have h₂ := Nat.pow_le_pow_right (by decide : 0<10) (show 1 ≤ t-1 by omega)
  have h₃ := Nat.le_mul_of_pos_left (10^(t-1)) hk
  have h₄ := Nat.mul_le_mul_left K h₂
  have hc : 2≤edge t l := by unfold edge;omega
  have h₅ := Nat.mul_le_mul_left (a m) (Nat.pow_le_pow_right (by decide : 0<10) hc)
  norm_num at h₂ h₄ h₅
  omega

def indices (m l : ℕ) := (Finset.Icc 2 (l+1)).filter fun i =>
  (series 1 i).Prime ∧ series 1 i ∣ m

def allowance (m t l K : ℕ) :=
  if K%9=1 then ∑ i ∈ indices m l, (i+exponentPlaces t l) else 1+exponentPlaces t l

end DecimalFixedPoint.Ones
