import SharperWords
import AffineCheck

/-! # Application to two equally long final primes -/

namespace DecimalFixedPoint.Affine

variable {p r q u P W s f t n ℓ : ℕ}

theorem equal_word (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) (hu : 1 ≤ u)
    (ha : OeisA67599.a (p^u*r*q) = p^u*r*q)
    (ht : (Nat.digits 10 q).length=(Nat.digits 10 r).length)
    (hw : 0<f) (hP : P<10^n) (hW : W<10^f) (hs : s<10^ℓ)
    (hstart : 0<P ∨ 0<W) (he : r=copies P W f t*10^ℓ+s)
    (hlen : (Nat.digits 10 r).length=n+f*t+ℓ) :
    (Nat.digits 10 r).length ≤ 2*(n+f+ℓ)+21 :=
  equal_of_power checked hp hr hq hpr hrq hu ha ht hw hP hW hs hstart he hlen

theorem thousand (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) (hu : 1 ≤ u)
    (ha : OeisA67599.a (p^u*r*q) = p^u*r*q)
    (hk : (Nat.digits 10 r).length=1000) (ht : (Nat.digits 10 q).length=1000)
    (hw : 0<f) (hP : P<10^n) (hW : W<10^f) (hs : s<10^ℓ)
    (hstart : 0<P ∨ 0<W) (he : r=copies P W f t*10^ℓ+s)
    (hlen : 1000=n+f*t+ℓ) : 490 ≤ n+f+ℓ := by
  have := equal_word hp hr hq hpr hrq hu ha (ht.trans hk.symm) hw hP hW hs hstart
    he (hk.trans hlen)
  omega

#print axioms equal_word
#print axioms thousand

end DecimalFixedPoint.Affine
