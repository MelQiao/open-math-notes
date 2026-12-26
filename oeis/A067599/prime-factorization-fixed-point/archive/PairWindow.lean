import PeriodWord
import Window
import PairLarge

/-! # Exact substring complexity for a fixed point supported on two primes -/

namespace DecimalFixedPoint.Progression

theorem period_three : period 2187 = 930 := by
  have hs : period 2187 ∣ 930 := order_iff.mpr (by decide +kernel)
  have hh : 0 < period 2187 := Nat.pos_of_dvd_of_pos hs (by decide)
  have hl := Nat.le_of_dvd (by decide : 0 < 930) hs
  have hc : ∀ i : Fin 930, 0 < i.val → ¬2177 ∣ 10^i.val-1 := by decide +kernel
  by_contra! h
  exact hc ⟨_,lt_of_le_of_ne hl h⟩ hh (order_iff.mp (dvd_refl _))

theorem pair_window {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : OeisA67599.a (p^u*q^v) = p^u*q^v) :
    (p=3 ∧ diversity q 4 = 931) ∨ (p=7 ∧ diversity q 3 = 200 ∧ diversity q 4 = 200) := by
  obtain ⟨rfl,cases⟩ := (classify hp hq hlt hu hv).mp he
  rw [pow_one] at he
  have ht_factor : ∀ r ∈ (p^u).primeFactors, r < q := by
    intro r hr
    rw [Nat.primeFactors_pow p (by omega),hp.primeFactors] at hr
    exact (Finset.mem_singleton.mp hr).trans_lt hlt
  have hm : 2 ≤ p^u := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  have hd := window_fixed (w:=4) hm hq ht_factor he
  have size {b c d : ℕ} (hc : b ≤ c) (heq : b*q=c*10^d+1) (hb : 0 < b) :
      d < (Nat.digits 10 q).length := by
    apply (Nat.lt_digits_length_iff (b:=10) (by decide) _).mpr
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right (10^d) hc).trans
      (by omega)) hb
  rcases cases with ⟨rfl,rfl,t,ht⟩ | ⟨rfl,rfl,t,ht⟩
  · have h : Nat.Prime ((370*10^(666+930*t)+1)/2177) := by
      rwa [← ht,Nat.mul_div_cancel_left q (by decide)]
    have hl : 87 ≤ t := le_of_not_gt (fun h' => DecimalFermat.fail37 h' h)
    have h₁ := hd (by decide)
    change _ = min _ (period 2187)+1 at h₁
    rw [period_three] at h₁
    have h₂ := size (b:=2177) (c:=3700) (d:=666+930*t-1) (by decide)
      (by rw [ht,show 3700=370*10 by rfl,mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)])
      (by decide)
    exact .inl ⟨rfl,by omega⟩
  · have h : Nat.Prime ((740*10^(136+199*t)+1)/2391) := by
      rwa [← ht,Nat.mul_div_cancel_left q (by decide)]
    have hl : 256 ≤ t := le_of_not_gt (fun h' => DecimalFermat.fail74 h' h)
    have h₁ := hd (by decide)
    change _ = min _ (period 2401)+1 at h₁
    rw [period_seven] at h₁
    have h₂ := size (b:=2391) (c:=7400) (d:=136+199*t-1) (by decide)
      (by rw [ht,show 7400=740*10 by rfl,mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)])
      (by decide)
    have h₃ := window_fixed (w:=3) hm hq ht_factor he (by decide)
    change _ = min _ (period 2401)+1 at h₃
    rw [period_seven] at h₃
    exact .inr ⟨rfl,by omega,by omega⟩

end DecimalFixedPoint.Progression
