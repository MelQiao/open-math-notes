import LastWord
import UniformRoot
import AffineCheck

/-! # A bound independent of the length of the last prime -/

namespace DecimalFixedPoint.Affine

variable {p r q u P W n s ℓ f t : ℕ}

theorem last_power
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hpr : p < r) (hrq : r < q)
    (hu : 1 ≤ u) (ha : OeisA67599.a (p^u*r*q)=p^u*r*q)
    (hw : 0<f) (hP : P<10^n) (hW : W<10^f) (hs : s<10^ℓ)
    (hstart : 0<P ∨ 0<W) (he : q=copies P W f t*10^ℓ+s)
    (hlen : (Nat.digits 10 q).length=n+f*t+ℓ) :
    (Nat.digits 10 r).length ≤ 2*(n+f+ℓ)+21 := by
  obtain ⟨hm,hm',_,hf,_⟩ := data checked hp hr hq hpr hrq hu ha
  have hm₀ : 2 ≤ p^u := by omega
  have hmax (x : ℕ) (hx : x ∈ (p^u).primeFactors) : x < r := by
    rw [Nat.primeFactors_pow p (by omega),hp.primeFactors] at hx
    exact (Finset.mem_singleton.mp hx).trans_lt hpr
  have hcode : OeisA67599.a (p^u)=p*shift u+u := by
    have hv := encode_pair hp hr hpr hu (by decide : 1≤1)
    rw [pow_one,append_prime hm₀ hr hmax] at hv
    change (OeisA67599.a (p^u)*shift r+r)*10+1=((p*shift u+u)*shift r+r)*shift 1+1 at hv
    rw [shift_digit (by decide : 0<1) (by decide)] at hv
    apply Nat.eq_of_mul_eq_mul_right (shift_pos r)
    omega
  have hk := (Nat.digits_length_le_iff (b:=10) (by decide) _).mpr hm'
  have ht := (Nat.sub_add_cancel (Uniform.shift_mono hrq.le)).symm
  by_contra! hb
  obtain ⟨w,v,hw',hv⟩ :=
    last_zero hm₀ hr hq hrq hmax ha ht hw hP hW hs hstart he hlen (by omega)
  rw [hcode] at hv
  exact nonzero hf (by omega) (by decide) hw' hv

end DecimalFixedPoint.Affine
