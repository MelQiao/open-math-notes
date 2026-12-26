import SparseBound
import PairLong

/-! # The only three-digit expressions divisible by the hypothetical last prime -/

namespace DecimalFixedPoint.SparseDigits

set_option exponentiation.threshold 103000 in
theorem pair_three {p q u v a b c i j k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hu : 1≤u) (hv : 1≤v)
    (he : OeisA67599.a (p^u*q^v) = p^u*q^v)
    (ha : 0<a) (ha' : a<10) (hb : 0<b) (hb' : b<10) (hc : 0<c) (hc' : c<10)
    (hi : i≤1857000000) (hj : j≤1857000000) (hk : k≤1857000000)
    (hf : q ∣ a*10^i+b*10^j+c*10^k) :
    ∃ e z : ℕ, a*10^i+b*10^j+c*10^k=e*10^z*((p^u-10)*q) ∧
      ((p=3 ∧ u=7 ∧ (e=1 ∨ e=2)) ∨ (p=7 ∧ u=4 ∧ (e=1 ∨ e=5))) := by
  have size (s : ℕ) (hs : s≤2401) (hl : 10^102225 ≤ s*q) : 10^102221 ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2401)
    apply le_trans _ (hl.trans (Nat.mul_le_mul_right q hs))
    rw [show 102225=4+102221 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ (by decide)
  have hl := pair_long hp hq hlt hu hv he
  obtain ⟨rfl,cases⟩ := (classify hp hq hlt hu hv).mp he
  rw [pow_one q] at hl
  rcases cases with ⟨rfl,rfl,t,ht⟩|⟨rfl,rfl,t,ht⟩
  · have ht' : 2177*q=37*10^(666+930*t+1)+1 := by
      rw [pow_succ,← mul_assoc,mul_right_comm]; exact ht
    obtain ⟨e,z,h,hx⟩ := fixed_bound (.inl rfl) (by decide) (by decide)
      (size _ (by decide) hl) ht' ha ha' hb hb' hc hc' hi hj hk hf
    rw [← ht'] at hx
    unfold allowed at h
    exact ⟨e,z,hx,.inl ⟨rfl,rfl,by omega⟩⟩
  have ht' : 2391*q=74*10^(136+199*t+1)+1 := by
    rw [pow_succ,← mul_assoc,mul_right_comm]; exact ht
  obtain ⟨e,z,h,hx⟩ := fixed_bound (.inr rfl) (by decide) (by decide)
    (size _ (by decide) hl) ht' ha ha' hb hb' hc hc' hi hj hk hf
  rw [← ht'] at hx
  unfold allowed at h
  exact ⟨e,z,hx,.inr ⟨rfl,rfl,by omega⟩⟩

end DecimalFixedPoint.SparseDigits
