import OnesTotal

/-! # A uniform linear bound unless the cofactor itself has small repunit primes -/

namespace DecimalFixedPoint.Ones

open OeisA67599 Tiles

variable {m q K l t S : ℕ}

private theorem ten (v : ℕ) : v+1 ≤ 10^v := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [pow_succ]
    omega

private theorem exp_length (h : l≤t) : exponentPlaces t l ≤ t/1000+4 := by
  apply (Nat.digits_length_le_iff (b:=10) (by decide) _).mpr
  rw [pow_add,show 10^4=10000 by decide]
  have := ten (t/1000)
  omega

private theorem root (h : 15*(l+2) ≤ t) :
    11*Nat.sqrt ((l+4)^2+8*(l+2)*t) ≤ 4*t+61*(l+2)+4 := by
  have hh : 121*((l+4)^2+8*(l+2)*t) ≤ (4*t+61*(l+2)+4)^2 := by
    nlinarith only [sq_nonneg (4*t-60*(l+2) : ℤ),h,Nat.zero_le l]
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul_left (11^2) (Nat.sqrt_le' _)).trans hh

theorem linear (h : t ≤ 1+l+2*edge t l+allowance m t l K)
    (ha : allowance m t l K ≤ 1+exponentPlaces t l+S) :
    t ≤ 16*(l+3)+2*S := by
  by_contra! h'
  have hr := root (l:=l) (t:=t) (by omega)
  have he := exp_length (l:=l) (t:=t) (by omega)
  unfold edge at h
  omega

theorem exceptional (h : t ≤ 1+l+2*edge t l+allowance m t l K)
    (h₀ : 16*(l+3)<t) :
    K%9=1 ∧ (indices m l).Nonempty := by
  have hh : 1+exponentPlaces t l < allowance m t l K := by
    by_contra! he
    have := linear (S:=0) h (by omega)
    omega
  unfold allowance at hh
  split at hh
  · rename_i hk
    refine ⟨hk,?_⟩
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hh
    omega
  omega

theorem repunit_linear (hm : 2 ≤ m) (hq : q.Prime)
    (hmax : ∀ p ∈ m.primeFactors, p<q) (ha : a (m*q)=m*q)
    (hd : 9*q+1=shift q) :
    let t := (Nat.digits 10 q).length
    ∃ K, 0<K ∧ m=K*10^t+1 ∧
      ∀ l, K<10^l → 16*(l+3)<t →
        K%90=1 ∧ ∃ i, i.Prime ∧ i≤l+1 ∧ (series 1 i).Prime ∧ series 1 i ∣ m := by
  obtain ⟨K,hk,h₀,h₁,h⟩ := repunit_excess hm hq hmax ha hd
  refine ⟨K,hk,h₀,fun l hl ht => ?_⟩
  obtain ⟨h₉,i,hi⟩ := exceptional (h l hl) ht
  obtain ⟨hi,hp,hd'⟩ := Finset.mem_filter.mp hi
  refine ⟨?_,i,index_prime hp,(Finset.mem_Icc.mp hi).2,hp,hd'⟩
  have h₂ : 10 ∣ shift q := by
    rw [shift]
    exact pow_one (10:ℕ) ▸ pow_dvd_pow 10 (show 1≤(Nat.digits 10 q).length by omega)
  obtain ⟨d,he⟩ := h₂
  have h₃ : 10*(K*d)=90*a m+K+9 := by
    linear_combination K*he.symm + K*hd.symm + 9*h₁
  omega

end DecimalFixedPoint.Ones
