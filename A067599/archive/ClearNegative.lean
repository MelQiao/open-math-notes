import ClearNarrow
import ClearTail

/-! # A multiple ending just short of a high power of ten -/

namespace DecimalFixedPoint.Clear

open OeisA67599 Progression

variable {m n q b D L K G R : ℕ}

private theorem clash (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (ha : a (m*q) = m*q) (hb : 0 < b) (hb' : b < 10^L) (hg : G < 10^L)
    (he : b*(m*q)+G = K*10^D) (hd : 10^(D-1) ≤ b*(m*q))
    (hr : m < 10^R) (hr' : 2*(R+L)+2 ≤ D) : False := by
  have eq := (last_prime_iff hm hq hmax).mp ha
  have h₁ : b*m < 10^(R+L) := by
    rw [pow_add,mul_comm b]
    exact Nat.mul_lt_mul_of_lt_of_le hr hb'.le (by positivity)
  have h₂ : (m-10)*G < 10^(R+L) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega : m-10 < 10^R) hg.le (by positivity)
  have ht : 10^(R+L+1) ≤ q := by
    by_contra! hh
    have hx := Nat.pow_le_pow_right (by decide : 0 < 10) (show R+L+(R+L+1) ≤ D-1 by omega)
    rw [pow_add 10 (R+L)] at hx
    have := Nat.mul_lt_mul_of_lt_of_le h₁ hh.le (by positivity)
    rw [mul_assoc] at this
    exact (hx.trans hd).not_gt this
  have h₃ : 10^(R+L+1) ∣ shift q :=
    Nat.pow_dvd_pow 10 ((Nat.lt_digits_length_iff (b:=10) (by decide) q).mpr ht).le
  have hd₁ : 10^(R+L+1) ∣ (m-10)*K*10^D :=
    dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 (by omega)) _
  have hd₂ : 10^(R+L+1) ∣ b*m*(10*a m)*shift q := dvd_mul_of_dvd_right h₃ _
  have hc : (m-10)*K*10^D = b*m*(10*a m)*shift q+(b*m+(m-10)*G) := by
    linear_combination b*m*eq - (m-10)*he
  rw [hc] at hd₁
  have h₄ := (Nat.dvd_add_iff_right hd₂).mpr hd₁
  have h₅ := Nat.le_of_dvd (by have := Nat.mul_pos hb (show 0 < m by omega);omega) h₄
  rw [pow_succ] at h₅
  omega

theorem negative (hn : 2 ≤ n) (ha : a n = n) (hL : 1 ≤ L)
    (hb : 0 < b) (hb' : b < 10^L) (hk : 0 < K) (hk' : K < 10^L) (hg : 0 < G) (hg' : G < 10^L)
    (he : b*n+G = K*10^D) (hs : threshold (few n 2) L ≤ D) : False := by
  have hd : L+1 ≤ D := by
    unfold threshold at hs
    nlinarith only [hs,Nat.zero_le (few n 2),Nat.zero_le ((few n 2)^2*L)]
  have hlow : 10^(D-1) ≤ b*n := by
    have h₁ := (Nat.le_mul_of_pos_left (10^D) hk)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 10) (show L ≤ D-1 by omega)
    have h₃ : 10^D = 10^(D-1)*10 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  obtain ⟨m,q,rfl,hm,hq,hmax⟩ := single_tail hn ha hL hb' (by omega) hlow
  have hq' : q ∈ (m*q).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_left _ _,by omega⟩
  obtain ⟨R,hr,hr'⟩ := head_bound hm hq hmax ha hL hs (by
    intro p hp
    have hp' : p ∈ (m*q).primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _,by omega⟩
    exact narrow hn ha hL hb hb' hk' hg hg' he (by omega) hp' hq' (hmax p hp))
  exact clash hm hq hmax ha hb hb' hg' he hlow hr hr'

end DecimalFixedPoint.Clear

