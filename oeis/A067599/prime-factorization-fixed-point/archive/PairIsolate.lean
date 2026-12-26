import CrossPair
import PairLong

/-! # In the two families the prime in a fixed point cannot screen another term -/

namespace DecimalFixedPoint.Diamond

set_option exponentiation.threshold 103000 in
theorem pair_unique {p q u v C d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : OeisA67599.a (p^u*q^v) = p^u*q^v) (hc : C = 37 ∨ C = 74)
    (hd : d ≤ 2600000000) (hf : q ∣ C*10^(d+1)+1) :
    (p = 3 ∧ u = 7 ∧ C = 37 ∧ 2177*q=C*10^(d+1)+1) ∨
    (p = 7 ∧ u = 4 ∧ C = 74 ∧ 2391*q=C*10^(d+1)+1) := by
  have size (s : ℕ) (hs : s ≤ 2401) (hl : 10^102225 ≤ s*q) : 10^102221 ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2401)
    apply le_trans _ (hl.trans (Nat.mul_le_mul_right q hs))
    rw [show 102225=4+102221 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ (by decide)
  have hb := pair_long hp hq hlt hu hv he
  obtain ⟨rfl, cases⟩ := (classify hp hq hlt hu hv).mp he
  rw [pow_one q] at hb
  rcases cases with ⟨rfl,rfl,t,ht⟩ | ⟨rfl,rfl,t,ht⟩
  · have ht' : 2177*q=37*10^(666+930*t+1)+1 := by
      rw [pow_succ,← mul_assoc,mul_right_comm];exact ht
    obtain ⟨hx,hy⟩ := isolate (.inl rfl) hc (by decide) (by omega) (by omega)
      (by omega) ht' hf (size _ (by decide) hb)
    rw [hx,hy] at ht'
    exact .inl ⟨rfl,rfl,hx.symm,ht'⟩
  · have ht' : 2391*q=74*10^(136+199*t+1)+1 := by
      rw [pow_succ,← mul_assoc,mul_right_comm];exact ht
    obtain ⟨hx,hy⟩ := isolate (.inr rfl) hc (by decide) (by omega) (by omega)
      (by omega) ht' hf (size _ (by decide) hb)
    rw [hx,hy] at ht'
    exact .inr ⟨rfl,rfl,hx.symm,ht'⟩

end DecimalFixedPoint.Diamond
