import SmallHeight
import Ones

/-! # The width of every earlier prime when the last prime is a repunit -/

namespace DecimalFixedPoint.Ones

open OeisA67599 Progression

variable {m p t K i j x l : ℕ}

theorem scale (hk : 0<K) (hk' : K<10^l) (hm : m=K*10^t+1)
    (he : 90*a m+(K+9)=K*10^t) :
    m<10^(l+t) ∧ a m<10^(l+t) := by
  have hh : 1<10^t := by
    have h : 0<t := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,pow_zero,mul_one] at he
      omega
    exact Nat.one_lt_pow h.ne' (by decide)
  have h := Nat.mul_le_mul_right (10^t) hk'
  rw [Nat.succ_mul] at h
  rw [pow_add]
  omega

private theorem cut_prime (hk : 0<K) (hk' : K<10^l) (hm : 2 ≤ m)
    (hp : p ∈ m.primeFactors) (h₀ : m=K*10^t+1)
    (he : 90*a m+(K+9)=K*10^t)
    (hi : (Nat.digits 10 p).length=l+j) :
    ∃ a c, 0<c ∧ 90*p+c=a*10^j ∧ a≤10^(l+2) ∧ c≤10^(l+2) := by
  have hl := (scale hk hk' h₀ he).2
  obtain ⟨M,x,S,hS,hA⟩ := prime_position hm hp
  have hs : p*10^x ≤ a m :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left p (M*shift p))).trans (by omega)
  have hp' := (Nat.prime_of_mem_primeFactors hp).pos
  have ht := (Nat.mul_le_mul_right (10^x) (shift_le hp')).trans_lt
    (by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (hs.trans_lt hl) (by decide))
  rw [shift,hi,← pow_add,mul_comm 10 (10^(l+t)),← pow_succ] at ht
  have h₁ := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp ht
  have hd : 10^j*10^x ∣ 90*a m+(K+9) := by
    rw [← pow_add,he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  rw [shift,hi,pow_add,← mul_assoc] at hA
  obtain ⟨a,c,_,hc,hc',_,h⟩ := extract (E:=0) hA hS (by omega : 0<K+9)
    (by simpa using hd)
  rw [add_zero] at h
  have hl' : 0<l := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hk'
    omega
  have hd' := Nat.pow_le_pow_right (by decide : 0<10) (show 1≤l from hl')
  rw [pow_add,show 10^2=100 by decide]
  refine ⟨a,c,hc,h,?_,by norm_num at hd';omega⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<10^j)
  rw [← h]
  have hp₀ := lt_shift p
  rw [shift,hi,pow_add] at hp₀
  have hx := Nat.le_mul_of_pos_right (10^l) (by positivity : 0<10^j)
  rw [mul_right_comm]
  norm_num at hd'
  omega

theorem square (hk : 0<K) (hk' : K<10^l) (hm : 2 ≤ m)
    (hp : p ∈ m.primeFactors) (h₀ : m=K*10^t+1)
    (he : 90*a m+(K+9)=K*10^t)
    (hi : (Nat.digits 10 p).length≤t) :
    let j := (Nat.digits 10 p).length-l
    j^2 ≤ 2*(l+2)*t+(l+4)*j := by
  dsimp
  by_cases h : (Nat.digits 10 p).length ≤ l
  · rw [Nat.sub_eq_zero_of_le h,zero_pow (by decide)]; omega
  have ht := (Nat.add_sub_of_le (le_of_not_ge h)).symm
  obtain ⟨a,c,hc,hh,ha,hc'⟩ := cut_prime hk hk' hm hp h₀ he ht
  have hd := Nat.dvd_of_mem_primeFactors hp
  rw [h₀] at hd
  exact Opposite.height hd hh hk hk' hc ha hc' ht.ge (by omega) (by omega)

end DecimalFixedPoint.Ones
