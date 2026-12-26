import OnesEnd
import WholeWord
import SmallSupport
import Smooth

/-! # With at most three distinct primes the last prime is not a repeated word -/

namespace DecimalFixedPoint.Ones

variable {n q f W t : ℕ}

theorem no_repunit (hn : 2 ≤ n) (ha : OeisA67599.a n=n)
    (hc : n.primeFactors.card ≤ 3) (hq : q ∈ n.primeFactors)
    (hm : ∀ p ∈ n.primeFactors, p ≤ q) : 9*q+1 ≠ shift q := by
  obtain ⟨p,hp,hl⟩ := smooth_bound hn ha
  obtain ⟨⟨x,hx,hx',hw⟩,_⟩ := small_support hn ha (by omega)
  have he : x=q := le_antisymm (hm x hx) (hx' q hq)
  rw [he] at hw
  have hl' := hl.trans (hm p hp)
  intro hd
  have := many hn ha hq hm (by omega) hw hd
  omega

theorem no_copies (hn : 2 ≤ n) (ha : OeisA67599.a n=n)
    (hc : n.primeFactors.card ≤ 3) (hq : q ∈ n.primeFactors)
    (hm : ∀ p ∈ n.primeFactors, p ≤ q) (hf : 1 ≤ f) (ht : 2 ≤ t)
    (hw : 10^(f-1) ≤ W) : q ≠ DecimalFixedPoint.Affine.copies 0 W f t := by
  intro he
  exact no_repunit hn ha hc hq hm (repeated (Nat.prime_of_mem_primeFactors hq) hf ht hw he)

end DecimalFixedPoint.Ones
