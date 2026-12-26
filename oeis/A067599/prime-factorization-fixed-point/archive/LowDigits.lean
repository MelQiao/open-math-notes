import LowEither
import WholeWord

/-! # Effective length bounds for the last prime, independently of multiplicities -/

namespace DecimalFixedPoint.LowLast

open OeisA67599 DecimalFixedPoint.Affine

variable {M p q v e u b c w L f W t : ℕ}

private theorem simplify_bound (hm : 1≤M) (hb : b ≤ L) (hc : c ≤ 9*L)
    (h : shift q ≤ (M+32)^2*(9*L)^3 ∨
      (shift q ≤ 10^162*b*M^2+c ∧ shift q ≤ 625*10^18*b*M^3+c)) :
    shift q ≤ 10^163*M^2*L^3 ∧ shift q ≤ 10^21*M^3*L^3 := by
  have h₂ : 1 ≤ M^2 := Nat.one_le_pow _ _ hm
  have h₃ : M^2 ≤ M^3 := Nat.pow_le_pow_right hm (by decide)
  have h₄ := Nat.le_self_pow (by decide : (3:ℕ)≠0) L
  have h₅ : L ≤ M^2 * L^3 := h₄.trans (Nat.le_mul_of_pos_left _ h₂)
  have h₆ : M^2 * L^3 ≤ M^3 * L^3 := Nat.mul_le_mul_right _ h₃
  rcases h with h|⟨h,h'⟩
  · have ht := Nat.mul_le_mul_right ((9*L)^3) (Nat.pow_le_pow_left
      (show M+32 ≤ 33*M by omega) 2)
    have ht' := h.trans ht
    have ht'' : shift q ≤ 793881*(M^2*L^3) := ht'.trans (le_of_eq (by ring))
    rw [mul_assoc (10^163),mul_assoc (10^21)]
    exact ⟨ht''.trans (Nat.mul_le_mul_right _ (by decide)),
      ht''.trans (Nat.mul_le_mul (by decide) h₆)⟩
  have hx := Nat.mul_le_mul_left (M^2) (hb.trans h₄)
  have hy := Nat.mul_le_mul_left (M^3) (hb.trans h₄)
  constructor
  · nlinarith only [h,hx,h₅,hc,Nat.zero_le (M^2*L^3)]
  nlinarith only [h',hy,h₅.trans h₆,hc,Nat.zero_le (M^3*L^3)]

private theorem places {g d : ℕ} (hd : d≠0)
    (hh : shift q ≤ 10^(g+1)*M^d*(10^w)^3) :
    (Nat.digits 10 q).length ≤ g+d*(Nat.digits 10 M).length+3*w := by
  have ht := hh.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (lt_shift M) hd) (by positivity)) (by positivity))
  rw [shift,shift,← pow_mul,← pow_mul,← pow_add,← pow_add] at ht
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp ht
  rw [mul_comm d,mul_comm 3]
  omega

theorem digits (hm : 1≤M) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hv : 1≤v) (he : 1≤e) (hmax : ∀ z ∈ M.primeFactors, z < p)
    (ha : a (M*p^v*q^e)=M*p^v*q^e)
    (hbp : 0<b) (hcp : 0<c) (hb : b ≤ 10^w) (hc : c ≤ 9*10^w) (hu : u ≤ 9*10^w)
    (hw : c*q+b=u*shift q) :
    (Nat.digits 10 q).length ≤
      min (162+2*(Nat.digits 10 M).length) (20+3*(Nat.digits 10 M).length)+3*w := by
  have hh := either hm hp hq hpq hv he hmax ha hbp hcp
    (hb.trans (Nat.le_mul_of_pos_left _ (by decide : 0<9))) hc hu hw
  have ht := simplify_bound hm hb hc hh
  rw [← min_add_add_right]
  exact le_min (places (g:=162) (by decide : 2≠0) ht.1)
    (places (g:=20) (by decide : 3≠0) ht.2)

theorem repunit (hm : 1≤M) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hv : 1≤v) (he : 1≤e) (hmax : ∀ z ∈ M.primeFactors, z < p)
    (ha : a (M*p^v*q^e)=M*p^v*q^e) (hw : 9*q+1=shift q) :
    (Nat.digits 10 q).length ≤
      min (162+2*(Nat.digits 10 M).length) (20+3*(Nat.digits 10 M).length) := by
  have h := digits (w:=0) (b:=1) (u:=1) (c:=9) hm hp hq hpq hv he hmax ha
    (by decide) (by decide) (by decide) (by decide) (by decide) (by rwa [one_mul])
  simpa using h

theorem repeated_word (hm : 1≤M) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hv : 1≤v) (he : 1≤e) (hmax : ∀ z ∈ M.primeFactors, z < p)
    (ha : a (M*p^v*q^e)=M*p^v*q^e) (hf : 1≤f) (ht : 2≤t) (hw : 10^(f-1)≤W)
    (hw' : q=copies 0 W f t) :
    (Nat.digits 10 q).length ≤
      min (162+2*(Nat.digits 10 M).length) (20+3*(Nat.digits 10 M).length) :=
  repunit hm hp hq hpq hv he hmax ha (Ones.repeated hq hf ht hw hw')

end DecimalFixedPoint.LowLast
