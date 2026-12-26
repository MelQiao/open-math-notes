import PairSeparation
import PairLong

/-! # Billions of digits of separation, uniform over every cofactor up to 10^256 -/

namespace DecimalFixedPoint.PowerOrder

open OeisA67599 Progression

variable {p q u v H c b m d : ℕ}

set_option exponentiation.threshold 103000

theorem pair_separation (hp : p.Prime) (hq : q.Prime)
    (hlt : p<q) (hu : 1≤u) (hv : 1≤v) (he : a (p^u*q^v)=p^u*q^v)
    (hfit : fits m d) (hlo : 10*a m < m-10) (hhi : m-10≤100*a m)
    (hm : m≤10^256) (hh : H<5550708900) (hf : q ∣ a m*10^H+1) :
    m=p^u ∧ H=(Nat.digits 10 q).length+1 :=
  pair_separation_at (K:=102223) hp hq hlt hu hv he 543 (by decide) (pair_long hp hq hlt hu hv he)
    hfit hlo hhi hm hh hf

theorem pair_no_two (hp : p.Prime) (hq : q.Prime)
    (hlt : p<q) (hu : 1≤u) (hv : 1≤v) (he : a (p^u*q^v)=p^u*q^v)
    (hc : 0<c) (hc' : c<10) (hb : 0<b) (hb' : b<10) (hh : H<5581375800) :
    ¬q ∣ c*10^H+b :=
  no_two_at (K:=102223) hp hq hlt hu hv he 546 (by decide) (pair_long hp hq hlt hu hv he)
    hc hc' hb hb' hh

theorem pair_period (hp : p.Prime) (hq : q.Prime)
    (hlt : p<q) (hu : 1≤u) (hv : 1≤v) (he : a (p^u*q^v)=p^u*q^v)
    (hh : 0<H) (hf : 10^H ≡ 1 [MOD q]) : 5581375800≤H :=
  pair_period_at (K:=102223) hp hq hlt hu hv he 546 (by decide) (pair_long hp hq hlt hu hv he) hh hf

end DecimalFixedPoint.PowerOrder
