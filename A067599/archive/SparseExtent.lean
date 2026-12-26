import PairOrigin
import PairLong
import SparseHalf

/-! # Three decimal digits in a multiple of the larger prime -/

namespace DecimalFixedPoint.SparseDigits

open OeisA67599 PowerOrder

variable {p q u v K a b c i j k : ℕ}

theorem pair_half_at (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1≤u) (hv : 1≤v) (he : OeisA67599.a (p^u*q^v)=p^u*q^v)
    (m : ℕ) (hk : 374*m+20≤K) (hl : 10^(K+2)≤p^u*q^v)
    (ha : 0<a) (ha' : a<10) (hb : 0<b) (hb' : b<10) (hc : 0<c) (hc' : c<10)
    (hi : i<K*(100*m)) (hj : j<K*(100*m)) (hk' : k<K*(100*m))
    (hf : q ∣ a*10^i+b*10^j+c*10^k) :
    canonical (OeisA67599.a (p^u)) ((Nat.digits 10 q).length+1) (a*10^i+b*10^j+c*10^k) := by
  obtain ⟨_,hD,hsize,_,hA,hd⟩ := pair_origin hp hq hlt hu hv he (by omega) hl
  have h := Nat.mul_le_mul_right (100*m) hD
  exact half_bound hA hd hsize (by omega) (pair_coeff hA m)
    ha ha' hb hb' hc hc' (hi.trans_le h) (hj.trans_le h) (hk'.trans_le h) hf

set_option exponentiation.threshold 103000 in
theorem pair_half (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hu : 1≤u) (hv : 1≤v) (he : OeisA67599.a (p^u*q^v)=p^u*q^v)
    (ha : 0<a) (ha' : a<10) (hb : 0<b) (hb' : b<10) (hc : 0<c) (hc' : c<10)
    (hi : i<2790687900) (hj : j<2790687900) (hk : k<2790687900)
    (hf : q ∣ a*10^i+b*10^j+c*10^k) :
    canonical (OeisA67599.a (p^u)) ((Nat.digits 10 q).length+1) (a*10^i+b*10^j+c*10^k) :=
  pair_half_at (K:=102223) hp hq hlt hu hv he 273 (by decide)
    (pair_long hp hq hlt hu hv he) ha ha' hb hb' hc hc' hi hj hk hf

end DecimalFixedPoint.SparseDigits

