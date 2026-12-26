import SplitScale

/-! # The allowed range of the difference between the last two lengths -/

namespace DecimalFixedPoint.Affine

open OeisA67599

variable {M A r q u v L i : ℕ} {b : ℤ}

theorem split_lengths (ha : 21 ≤ A) (hl : 100*A+100 < M)
    (hh : M ≤ 10000*A+1110)
    (h₁ : 4*M^2*A ≤ 10^i*(M+100)^2) (h₂ : 10^(i/2)*(M+100) ≤ M^2*A+1) :
    (Nat.digits 10 M).length ≤ i+4 ∧ i+5 ≤ 4*(Nat.digits 10 M).length := by
  have hm : 0 < M := by omega
  have hA : 2*A ≤ 10^i := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (M+100)^2 by positivity)
    exact le_trans (by nlinarith [show (M+100)^2 ≤ 2*M^2 by nlinarith,
      Nat.mul_le_mul_left (2*A) (show (M+100)^2 ≤ 2*M^2 by nlinarith)]) h₁
  have hs : 10^(i/2+2) < M^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=M+100)
    rw [pow_add,pow_two]
    have ht := Nat.mul_lt_mul_of_pos_left hl (pow_pos hm 2)
    have hk := Nat.mul_le_mul_right 100 h₂
    nlinarith [sq_nonneg (M:ℤ)]
  constructor
  · apply (Nat.digits_length_le_iff (b := 10) (by decide) M).mpr
    rw [pow_add]
    norm_num
    omega
  · have hz : 10^(i/2+2) < 10^((Nat.digits 10 M).length*2) := by
      rw [pow_mul]
      exact hs.trans (Nat.pow_lt_pow_left (lt_shift M) (by decide))
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hz
    omega

theorem split_or_short (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime) (hrq : r < q)
    (hb : ∀ p ∈ M.primeFactors, p < r) (ha : a (M*r*q)=M*r*q)
    (ht : (Nat.digits 10 q).length=i+(Nat.digits 10 r).length)
    (h : (v:ℤ)*r=(u:ℤ)*shift r+b) (hu : 0<u)
    (hu' : u ≤ L) (hb' : b.natAbs ≤ L) (hv' : v ≤ L) :
    shift r < 11*10^i*((M+10)*L)^2 ∨
      ((Nat.digits 10 M).length ≤ i+4 ∧ i+5 ≤ 4*(Nat.digits 10 M).length ∧
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
          x+y=10^(i%2)*10^(i/2)*(M+100) ∧ x*y=10^(i%2)*M^2*a M) := by
  obtain ⟨_,hA,lo,hi,hc,hd⟩ := last_two_info hm hr hq hrq hb ha
  by_cases he : evalAt M (a M) 1 i 0 (M*u) (10*(v:ℤ)-M*b) = 0
  · have hm' : 0 < M := by omega
    have ha' : 0 < a M := by omega
    have hh := split_interval hm' ha' (by positivity) he
    have hh' := split_lengths hA lo hi hh.1 hh.2
    exact .inr ⟨hh'.1,hh'.2,split_scale hm' ha' (by positivity) he⟩
  left
  have hq' : 10^0*shift q=10^i*shift r^1 := by
    unfold shift
    rw [pow_zero,one_mul,pow_one,ht,pow_add]
  simpa only [Nat.max_zero] using
    sharper (by omega) lo hr.pos hc hd hq' h hu hu' hb' hv' he

/-- A short decimal description forces the length gap into a finite interval
and splits the quadratic into two positive integer factors. -/
theorem split_word {f W P n s ℓ t : ℕ} (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime)
    (hrq : r < q) (hb : ∀ p ∈ M.primeFactors, p < r) (ha : a (M*r*q)=M*r*q)
    (ht : (Nat.digits 10 q).length=i+(Nat.digits 10 r).length)
    (hw : 0<f) (hp : P<10^n) (hW : W<10^f) (hs : s<10^ℓ)
    (hstart : 0<P ∨ 0<W) (he : r=copies P W f t*10^ℓ+s)
    (hlen : (Nat.digits 10 r).length=n+f*t+ℓ)
    (hsmall : i+((Nat.digits 10 (M+10)).length+(n+f+ℓ))*2+1 <
      (Nat.digits 10 r).length) :
    (Nat.digits 10 M).length ≤ i+4 ∧ i+5 ≤ 4*(Nat.digits 10 M).length ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
        x+y=10^(i%2)*10^(i/2)*(M+100) ∧ x*y=10^(i%2)*M^2*a M := by
  obtain ⟨u,v,b,h,hu,hu',hb',hv'⟩ := description hw hp hW hs hstart he hlen
  refine (split_or_short hm hr hq hrq hb ha ht h hu hu' hb' hv').resolve_left ?_
  apply not_lt.mpr
  calc
    _ ≤ 10^2*10^i*(shift (M+10)*10^(n+f+ℓ))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (lt_shift _).le) _)
    _ ≤ shift r := by
      unfold shift
      rw [← pow_add,← pow_add,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

end DecimalFixedPoint.Affine
