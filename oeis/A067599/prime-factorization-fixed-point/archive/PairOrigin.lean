import BinomialDigits
import TwoPrimes

/-! # Applying the effective period estimate to the two prime-pair families -/

namespace DecimalFixedPoint.PowerOrder

open OeisA67599

variable {p q u v A D K H : ℕ}

theorem pair_origin (hp : p.Prime) (hq : q.Prime)
    (hlt : p<q) (hu : 1≤u) (hv : 1≤v) (he : a (p^u*q^v)=p^u*q^v)
    (hk : 2≤K) (hl : 10^(K+2)≤p^u*q^v) :
    let D := (Nat.digits 10 q).length+1
    v=1 ∧ K≤D ∧ 10^(D-2)≤q ∧ (p^u=2187 ∨ p^u=2401) ∧
    (a (p^u)=37 ∨ a (p^u)=74) ∧ q ∣ a (p^u)*10^D+1 := by
  obtain ⟨rfl,cases⟩ := (classify hp hq hlt hu hv).mp he
  rw [pow_one q] at he hl
  have hm : 2≤p^u := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  have hmax : ∀ r ∈ (p^u).primeFactors, r<q := by
    intro r hr
    rw [Nat.primeFactors_pow p (by omega),hp.primeFactors] at hr
    exact (Finset.mem_singleton.mp hr).trans_lt hlt
  have hd := (last_prime_iff hm hq hmax).mp he
  unfold shift at hd
  rw [show ∀ w : ℕ, 10*a (p^u)*10^w=a (p^u)*10^(w+1) from fun w => by ring] at hd
  have hs : p^u=2187 ∨ p^u=2401 := by
    rcases cases with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> decide
  have hz : 10^(K-2)≤q := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<10^4)
    rw [← pow_add,show 4+(K-2)=K+2 by omega]
    exact hl.trans (Nat.mul_le_mul_right _ (by omega))
  have hk' := (Nat.lt_digits_length_iff (b:=10) (by decide) q).mpr hz
  refine ⟨rfl,by omega,?_,hs,?_,dvd_of_mul_left_eq _ hd⟩
  · exact (Nat.lt_digits_length_iff (b:=10) (by decide) _).mp (by omega)
  rcases hs with h|h <;> rw [h] <;> decide +kernel

theorem pair_coeff (ha : A=37 ∨ A=74) (k : ℕ) : A^(100*k)≤10^(187*k) := by
  rw [pow_mul,pow_mul]
  apply Nat.pow_le_pow_left
  rcases ha with rfl|rfl <;> decide +kernel

theorem pair_period_at (hp : p.Prime) (hq : q.Prime)
    (hlt : p<q) (hu : 1≤u) (hv : 1≤v) (he : a (p^u*q^v)=p^u*q^v)
    (k : ℕ) (hk : 187*k+5≤K) (hl : 10^(K+2)≤p^u*q^v)
    (hh : 0<H) (hf : 10^H ≡ 1 [MOD q]) : K*(100*k)≤H := by
  obtain ⟨_,hD,hsize,_,hA,hd⟩ := pair_origin hp hq hlt hu hv he (by omega) hl
  have hm : 2≤p^u := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  exact (Nat.mul_le_mul_right _ hD).trans
    (effective (by omega) (code_ne hm) hd (pair_coeff hA k) (hk.trans hD) hsize hh hf)

end DecimalFixedPoint.PowerOrder
