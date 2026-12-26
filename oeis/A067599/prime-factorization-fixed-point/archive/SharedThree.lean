import SharedPrefix
import SharedPowers

/-! # Apply the reciprocal identity to three actual decimal fixed points -/

namespace DecimalFixedPoint.Shared

open OeisA67599

/-- The last two primes each occur once. -/
structure LastPair (M r q : ℕ) : Prop where
  lower : 2 ≤ M
  prime : r.Prime
  before : ∀ p ∈ M.primeFactors, p < r
  last : r < q
  fixed : a (M*r*q) = M*r*q

variable {M N P r s v q x y z e f g i j k l t : ℕ}

private theorem divisible_shift (hr : 10^l ≤ r) : 10^(l+1) ∣ shift r := by
  exact Nat.pow_dvd_pow _
    ((Nat.lt_digits_length_iff (b:=10) (by decide) (k:=l) r).mpr hr)

private theorem rate (hr : r < q) (hz : 10*shift q = z*shift r)
    (hk : 10*k*z < M) : 100*k < M := by
  have he : shift r ≤ shift q := Nat.pow_le_pow_right (by decide : 0 < 10)
    ((Nat.digits_length_le_iff (b:=10) (by decide) r).mpr (hr.trans (lt_shift q)))
  have hz' : 10 ≤ z := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left 10 he).trans_eq hz) (shift_pos r)
  linarith only [hk,Nat.mul_le_mul_left (10*k) hz']

private theorem unit (h : LastPair M r q) (hq : q.Prime) :
    M.Coprime (10*(10*shift q)) := by
  obtain ⟨_,_,_,hl,_,he⟩ := last_two_bounds h.lower h.prime hq h.before h.last h.fixed
  have ht : M*r*q=1+10*(a (M*r)*shift q+q) := by
    have hc := congrArg (· * q) (Nat.sub_add_cancel (by omega : 10 ≤ M*r))
    rw [Nat.add_mul,he] at hc
    linarith only [hc]
  have hu : Nat.Coprime 10 M := by
    apply Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right M r) q)
    rw [ht,mul_comm 10]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  exact hu.symm.mul_right (hu.symm.mul_right (hu.symm.pow_right _))

/-- A digit-scale formulation. It also applies to non-power M, N and P. -/
theorem line_of_fixed (h₁ : LastPair M r q) (h₂ : LastPair N s q) (h₃ : LastPair P v q)
    (hq : q.Prime) (hx : N*s < M*r) (hy : P*v < N*s)
    (hM : M ≤ 10^t) (hN : N ≤ 10^t) (hP : P ≤ 10^t)
    (hr : 10^l ≤ r) (hs : 10^l ≤ s) (hv : 10^l ≤ v)
    (ht : 3*t ≤ l+3) (hlarge : 10 < v) :
    ∃ i j k, i = j+k ∧ 0 < j ∧ 0 < k ∧ 100*i < M ∧ 100*j < N ∧
      M*r=P*v+10*i*(10*shift q) ∧ N*s=P*v+10*j*(10*shift q) ∧
      N*P*j+M*N*k=M*P*i := by
  obtain ⟨i,z,T,h⟩ := collision h₁.lower h₃.lower h₁.prime h₃.prime hq h₁.before h₃.before
    h₁.last h₃.last (hy.trans hx) h₁.fixed h₃.fixed
  obtain ⟨j,w,T',h'⟩ := collision h₂.lower h₃.lower h₂.prime h₃.prime hq h₂.before h₃.before
    h₂.last h₃.last hy h₂.fixed h₃.fixed
  have ht' : T'=T := Nat.eq_of_mul_eq_mul_right (shift_pos v) (h'.2.2.1.symm.trans h.2.2.1)
  subst T'
  have hi := rate h₁.last h.2.1 h.2.2.2.1
  have hj := rate h₂.last h'.2.1 h'.2.2.2.1
  have hx' := h.2.2.2.2.1
  have hy' := h'.2.2.2.2.1
  have hij : j < i := by
    rw [hx',hy'] at hx
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left hx))
  obtain ⟨k,hk,he⟩ : ∃ k, 0 < k ∧ i=j+k := ⟨i-j,by omega,by omega⟩
  have hc := h₃.prime.coprime_iff_not_dvd.mpr
    (show ¬v ∣ 10 from fun h => hlarge.not_ge (Nat.le_of_dvd (by decide) h))
  have hw : (10^t)^2*i < 10^(l+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=100)
    calc
      _ = (10^t)^2*(100*i) := by ring
      _ < (10^t)^2*10^t := Nat.mul_lt_mul_of_pos_left (hi.trans_le hM) (by positivity)
      _ = 10^(3*t) := by rw [show 3*t=t*2+t by omega,pow_add,pow_mul]
      _ ≤ 10^(l+3) := Nat.pow_le_pow_right (by decide) ht
      _ = 100*10^(l+1) := by rw [show l+3=2+(l+1) by omega,pow_add];rfl
  exact ⟨i,j,k,he,h'.1,hk,hi,hj,hx',hy',reciprocal_line h h'
    (divisible_shift hr) (divisible_shift hs) (divisible_shift hv)
    (hc.symm.pow_left _) he hM hN hP hw⟩

private theorem prime_avoid (hx : x.Prime) (hv : v.Prime) (he : 0 < e)
    (hM : x^e < 10^t) (ht : t ≤ l) (hu : 10^l ≤ v) : ¬ x ∣ v := by
  have hl : x < v := (lt_of_le_of_lt (Nat.le_self_pow he.ne' x) hM).trans_le
    ((Nat.pow_le_pow_right (by decide) ht).trans hu)
  exact hx.coprime_iff_not_dvd.mp ((Nat.coprime_primes hx hv).mpr hl.ne)

theorem no_three_powers (h₁ : LastPair (x^e) r q) (h₂ : LastPair (y^f) s q)
    (h₃ : LastPair (z^g) v q) (hq : q.Prime)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hxy : y^f*s < x^e*r) (hyz : z^g*v < y^f*s)
    (hM : x^e < 10^t) (hN : y^f < 10^t) (hP : z^g < 10^t)
    (hr : 10^l ≤ r) (hs : 10^l ≤ s) (hv : 10^l ≤ v)
    (ht : 3*t ≤ l+3) (htl : t ≤ l) (hlarge : 10 < v) : False := by
  obtain ⟨i,j,k,hij,hj,hk,hi,hj',h₄,h₅,h₆⟩ :=
    line_of_fixed h₁ h₂ h₃ hq hxy hyz hM.le hN.le hP.le hr hs hv ht hlarge
  exact no_power_line hx hy hz hf hg (prime_avoid hy h₃.prime hf hN htl hv)
    (prime_avoid hx h₂.prime he hM htl hs) (prime_avoid hz h₁.prime hg hP htl hr)
    (unit h₁ hq) (unit h₂ hq) h₄ h₅ hij hj hk (by omega) (by omega) h₆

end DecimalFixedPoint.Shared
