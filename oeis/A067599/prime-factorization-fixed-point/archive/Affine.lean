import AffineGrowth
import AffineCheck

/-! # The decimal structure of the middle prime when the last two primes are simple -/

namespace DecimalFixedPoint.Affine

variable {p r q u a c L d i j ℓ P W s w t : ℕ} {b : ℤ}
variable (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hpr : p < r) (hrq : r < q)
  (hu : 1 ≤ u) (ha : OeisA67599.a (p^u*r*q) = p^u*r*q)
include hp hr hq hpr hrq hu ha

theorem affine_bound (hd : 1 ≤ d) (ht : j+(Nat.digits 10 q).length=i+(Nat.digits 10 r).length*d)
    (h : (c:ℤ)*r=(a:ℤ)*shift r+b) (hpos : 0<a)
    (ha' : a ≤ L) (hb' : b.natAbs ≤ L) (hc' : c ≤ L) :
    shift r ≤ 1100*(p*shift u+u+1)*10^(max i j)*((p^u+10)*L)^(d+1) := by
  obtain ⟨hm,_,_,hf,hb⟩ := data checked hp hr hq hpr hrq hu ha
  refine height hf hm hr.pos hb hd ?_ h hpos ha' hb' hc'
  unfold shift
  rw [← pow_mul,← pow_add,← pow_add,ht]

theorem quadratic (h : (c:ℤ)*r=(a:ℤ)*shift r+b) (hpos : 0<a)
    (ha' : a ≤ 10^ℓ) (hb' : b.natAbs ≤ 10^ℓ) (hc' : c ≤ 10^ℓ) :
    let k := (Nat.digits 10 r).length
    let m := (Nat.digits 10 q).length
    k*k ≤ 24*k+(11+ℓ)*(2*m+3*k) := by
  obtain ⟨hm,hm',hA,hf,hb⟩ := data checked hp hr hq hpr hrq hu ha
  exact growth hf hm hm' hA hr.pos hrq.le hb h hpos ha' hb' hc'

theorem equal_length (hl : (Nat.digits 10 q).length=(Nat.digits 10 r).length)
    (h : (c:ℤ)*r=(a:ℤ)*shift r+b) (hpos : 0<a)
    (ha' : a ≤ 10^ℓ) (hb' : b.natAbs ≤ 10^ℓ) (hc' : c ≤ 10^ℓ) :
    (Nat.digits 10 r).length ≤ 2*ℓ+31 := by
  obtain ⟨hm,hm',hA,hf,hb⟩ := data checked hp hr hq hpr hrq hu ha
  rw [show shift q=shift r by unfold shift;rw [hl]] at hb
  exact flat hf hm hm' hA hr.pos hb h hpos ha' hb' hc'

/-- Write r as P followed by t copies of W and a suffix s. Keeping a single
copy of W gives a description of length i+w+j, counting leading zeroes. -/
theorem repeated_word (hw : 0 < w) (hp' : P < 10^i) (hW : W < 10^w)
    (hs : s < 10^j) (hstart : 0 < P ∨ 0 < W)
    (he : r=copies P W w t*10^j+s) (hlen : (Nat.digits 10 r).length=i+w*t+j) :
    let k := (Nat.digits 10 r).length
    let m := (Nat.digits 10 q).length
    k*k ≤ 24*k+(11+(i+w+j))*(2*m+3*k) ∧
      (m=k → k ≤ 2*(i+w+j)+31) := by
  obtain ⟨a,c,b,h,hpos,ha',hb',hc'⟩ := description hw hp' hW hs hstart he hlen
  exact ⟨quadratic hp hr hq hpr hrq hu ha h hpos ha' hb' hc',
    fun hl => equal_length hp hr hq hpr hrq hu ha hl h hpos ha' hb' hc'⟩

#print axioms affine_bound
#print axioms repeated_word

end DecimalFixedPoint.Affine
