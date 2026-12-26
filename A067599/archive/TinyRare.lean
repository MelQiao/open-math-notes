import TinySolutions

/-! # Isolate the one additional primality test used by the cofactor bound -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Progression

theorem rare {m q d : ℕ} (hm : 2 ≤ m) (hq : Nat.Prime q) (hb : m-10 < 10^6)
    (hmax : ∀ p ∈ m.primeFactors, p < q) (ha : a (m*q) = m*q)
    (hd : (Nat.digits 10 q).length = d) (h₀ : ¬Nat.Prime ((35730*10^262474+1)/83339)) :
    m = 2187 ∨ m = 2401 ∨ (345812 ≤ d ∧
      (d ≤ 1000000 → (d,m-10,10*a m) ∈ exceptions.tail) ∧
      (d < 581045 → m = 83349 ∨ m = 250047)) := by
  by_cases he : d ≤ 1000000
  · rcases possibilities hm hq hb hmax ha hd he with h|h|ht
    · exact .inl h
    · exact .inr (.inl h)
    have eq := (last_prime_iff hm hq hmax).mp ha
    have hl := (prefix_range hq eq).1
    rw [shift,hd] at eq
    have hp : Nat.Prime ((10*a m*10^d+1)/(m-10)) := by
      rw [←eq,Nat.mul_div_cancel_left _ (by omega : 0 < m-10)]
      exact hq
    obtain ⟨h₁,h₂,h₃⟩ := reduced ht hp h₀
    exact .inr (.inr ⟨h₁,fun _ => h₂,h₃⟩)
  exact .inr (.inr ⟨by omega,fun h => (he h).elim,by omega⟩)

end DecimalFixedPoint.Tiny

