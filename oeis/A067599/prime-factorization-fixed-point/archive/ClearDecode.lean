import ClearRecover
import ClearNegative

/-! # Recover the true denominator without guessing the signs of the low terms -/

namespace DecimalFixedPoint.Clear

open OeisA67599 Progression

variable {m n q b D L K G X Y : ℕ}

theorem fraction (hm : 2 ≤ m) (hq : q.Prime) (hmax : ∀ p ∈ m.primeFactors, p < q)
    (ha : a (m*q) = m*q) (he : (m-10)*G = b*m) (hb : m-10 ∣ b) :
    b = (m-10)*Nat.gcd b G ∧ G = m*Nat.gcd b G := by
  have eq := (last_prime_iff hm hq hmax).mp ha
  have h₀ := (prefix_range hq eq).1
  have hf : fits m (Nat.digits 10 q).length := ⟨q,eq.symm⟩
  have hcop : (m-10).Coprime m := by
    have h := Nat.coprime_self_add_right.mpr (coprime hf).symm
    rwa [Nat.sub_add_cancel (by omega : 10 ≤ m)] at h
  obtain ⟨v,hv⟩ := hb
  have hg : G = m*v := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m-10)
    rw [he,hv]
    ring
  rw [hv,hg,Nat.gcd_mul_right,hcop.gcd_eq_one,one_mul]
  exact ⟨rfl,rfl⟩

theorem decode (hn : 2 ≤ n) (ha : a n = n) (hL : 1 ≤ L)
    (hb : 0 < b) (hb' : b < 10^L) (hk : 0 < K) (hk' : K < 10^L)
    (hx : X < 10^L) (hy : Y < 10^L)
    (he : b*n+X = K*10^D+Y) (hs : threshold (few n 2) L ≤ D) :
    b+X < Y ∧ ∃ m q, n = m*q ∧ 2 ≤ m ∧ Nat.Prime q ∧ (∀ p ∈ m.primeFactors, p < q) ∧
      b = (m-10)*Nat.gcd b (Y-X) ∧ Y-X = m*Nat.gcd b (Y-X) := by
  by_cases h : Y < X
  · exact (negative hn ha hL hb hb' hk hk' (by omega : 0 < X-Y)
      (by omega) (by omega) hs).elim
  obtain ⟨hlt,m,q,rfl,hm,hq,hmax,he',hb₀⟩ := recover hn ha hL hb hb' hk hk'
    (by omega : Y-X < 10^L) (by omega) hs
  exact ⟨by omega,m,q,rfl,hm,hq,hmax,fraction hm hq hmax ha he' hb₀⟩

end DecimalFixedPoint.Clear

