import OrderShear
import PairLong

/-! # The decimal period of the reciprocal of the last prime in a pair -/

namespace DecimalFixedPoint.PowerOrder

variable {p q u v h : ℕ}

private theorem not_ten {A : ℕ} (h₁ : 10 < A) (h₂ : A < 100) (r : ℕ) :
    A ≠ 10^r := by
  rcases le_or_gt 2 r with hr|hr
  · exact (h₂.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) hr)).ne
  exact ((Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : r ≤ 1)).trans_lt h₁).ne'

set_option exponentiation.threshold 103000 in
private theorem last_size {s : ℕ} (hs : s ≤ 2401) (he : 10^102225 ≤ s*q) :
    2*10^(18*5678+1) ≤ q := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2401)
  apply le_trans _ (he.trans (Nat.mul_le_mul_right q hs))
  rw [← mul_assoc,show 102225=20+(18*5678+1) by rfl,pow_add 10 20]
  exact Nat.mul_le_mul_right _ (by decide +kernel)

set_option exponentiation.threshold 103000 in
theorem pair_reciprocal (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : OeisA67599.a (p^u*q^v) = p^u*q^v)
    (hh : 0 < h) (hper : 10^h ≡ 1 [MOD q]) :
    4352357340 ≤ h := by
  have hb := pair_long hp hq hlt hu hv he
  obtain ⟨rfl, cases⟩ := (classify hp hq hlt hu hv).mp he
  rw [pow_one q] at hb
  rcases cases with ⟨rfl,rfl,t,ht⟩ | ⟨rfl,rfl,t,ht⟩
  · have hl := last_size (by decide) hb
    have hd : q ∣ 37*10^(666+930*t+1)+1 := by
      rw [pow_succ,show 37*(10^(666+930*t)*10)=370*10^(666+930*t) by rw [← mul_assoc,mul_right_comm]; rfl,← ht]
      exact dvd_mul_left _ _
    have hx : 2*10^(2*(9*5678)) ≤ q :=
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 10)
        (by decide : 2*(9*5678) ≤ 18*5678+1))).trans hl
    exact quadratic (u:=5) (v:=9) (t:=5678) hd (not_ten (by decide) (by decide))
      (by decide) (by decide) (by decide +kernel)
      hx hh hper
  · have hd : q ∣ 74*10^(136+199*t+1)+1 := by
      rw [pow_succ,show 74*(10^(136+199*t)*10)=740*10^(136+199*t) by rw [← mul_assoc,mul_right_comm]; rfl,← ht]
      exact dvd_mul_left _ _
    exact even74 (t:=5678) hd (not_ten (by decide) (by decide)) (last_size (by decide) hb) hh hper

end DecimalFixedPoint.PowerOrder
