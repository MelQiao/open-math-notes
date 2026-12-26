import Fermat37
import Fermat74
import TwoPrimes

/-! # A lower bound of 51,083 digits for two distinct primes -/

namespace DecimalFixedPoint

private theorem from_width {q c s b d bound : ℕ} (hc : 100 ≤ c) (hb : b ≤ s)
    (hd : bound ≤ d) (he : b*q = c*10^d+1) : 10^(bound+2) ≤ s*q := by
  calc
    _ = 100*10^bound := by rw [pow_add,mul_comm]; rfl
    _ ≤ c*10^d := Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide) hd)
    _ ≤ c*10^d+1 := Nat.le_succ _
    _ = b*q := he.symm
    _ ≤ _ := Nat.mul_le_mul_right _ hb

/-- Additional certificates need only address indices beyond the first two batches. -/
theorem threshold {B : ℕ}
    (e37 : ∀ t : ℕ, 87 ≤ t → 666+930*t < B → ¬Nat.Prime ((370*10^(666+930*t)+1)/2177))
    (e74 : ∀ t : ℕ, 256 ≤ t → 136+199*t < B → ¬Nat.Prime ((740*10^(136+199*t)+1)/2391))
    {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1 ≤ u) (hv : 1 ≤ v) (he : OeisA67599.a (p^u*q^v) = p^u*q^v) :
    10^(B+2) ≤ p^u*q^v := by
  obtain ⟨rfl, cases⟩ := (classify hp hq hlt hu hv).mp he
  rw [pow_one q]
  rcases cases with ⟨rfl,rfl,t,ht⟩ | ⟨rfl,rfl,t,ht⟩
  · have h : Nat.Prime ((370*10^(666+930*t)+1)/2177) := by
      rwa [← ht, Nat.mul_div_cancel_left q (by decide)]
    have hl : 87 ≤ t := le_of_not_gt (fun h' => DecimalFermat.fail37 h' h)
    exact from_width (by decide) (by decide) (le_of_not_gt (fun h' => e37 t hl h' h)) ht
  · have h : Nat.Prime ((740*10^(136+199*t)+1)/2391) := by
      rwa [← ht, Nat.mul_div_cancel_left q (by decide)]
    have hl : 256 ≤ t := le_of_not_gt (fun h' => DecimalFermat.fail74 h' h)
    exact from_width (by decide) (by decide) (le_of_not_gt (fun h' => e74 t hl h' h)) ht

set_option exponentiation.threshold 52000 in
theorem pair_large {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1 ≤ u) (hv : 1 ≤ v) (he : OeisA67599.a (p^u*q^v) = p^u*q^v) :
    10^51082 ≤ p^u*q^v :=
  threshold (B := 51080) (by intros;omega) (by intros;omega) hp hq hlt hu hv he

end DecimalFixedPoint
