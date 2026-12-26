import OnesCarry

/-! # A quadratic obstruction for three trailing primes of multiplicity one -/

namespace DecimalFixedPoint.Ones

open OeisA67599

variable {B C s r q z L Q R T K A : ℕ}

/-- The polynomial is 9000 B s² + b s + 900 (u Q + T) with
u = 9000 C L + 900 + z and b = B (u + 99 T) + (8100000 - B z) Q. -/
def squareTest (B C z L Q T : ℕ) : Prop :=
  let u : ℤ := 9000*(C:ℤ)*L+900+z
  let b : ℤ := (B:ℤ)*(u+99*T)+(8100000-(B:ℤ)*z)*Q
  ∃ x : ℤ, b^2-32400000*(B:ℤ)*(u*Q+T)=x^2

theorem quadratic
    (h : B*s*z*Q=(810000*A+900*z)*Q + B*s*(900*A+z+99*T)+900*T)
    (ha : A=10*C*L+10*s+1) : squareTest B C z L Q T := by
  subst A
  zify at h
  let u : ℤ := 9000*(C:ℤ)*L+900+z
  let b : ℤ := (B:ℤ)*(u+99*T)+(8100000-(B:ℤ)*z)*Q
  refine ⟨b+18000*(B:ℤ)*s,?_⟩
  unfold b u
  linear_combination 36000*(B:ℤ)*h

private theorem tenMod (t : ℕ) : 10^t%3=1 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ,Nat.mul_mod,ih]

theorem mod_three (hs : s.Prime) (hr : r.Prime) (h₀ : 3 < s) (h₁ : s < r)
    (h : B*s*r=(900*A+z)*shift r+1) : z%3=2 ↔ B%3=0 := by
  have hu : 3 ∣ B*s*r ↔ 3 ∣ B := by
    have hp : Nat.Prime 3 := by decide
    rw [hp.dvd_mul,hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hr,Nat.prime_dvd_prime_iff_eq hp hs]
    omega
  rw [h,Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,
    Nat.mul_mod,Nat.add_mod (900*A) z,shift,tenMod,show 900*A%3=0 from
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide) _)] at hu
  omega

private theorem minProduct (hl : s < L) (ht : 0 < T)
    (h : B*s*z*Q=(810000*A+900*z)*Q + B*s*(900*A+z+99*T)+900*T)
    (ha : A=10*C*L+10*s+1) : 8100000*(C+1) < B*z := by
  have hh : 810000*A+900*z < B*s*z := by
    apply Nat.lt_of_mul_lt_mul_right (a := Q)
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := s)
  rw [mul_right_comm B z s]
  have hC := Nat.mul_le_mul_left C hl.le
  nlinarith only [hh,ha,hC,Nat.zero_le z]


/-- No bound is imposed on any of the last three primes. -/
theorem three_blocks (hB : 2 ≤ B) (hs : s.Prime) (hr : r.Prime) (hq : q.Prime)
    (hs' : 3 < s) (hl : 11 < q) (hsr : s < r) (hrq : r < q)
    (hmax : ∀ x ∈ B.primeFactors, x < s) (ha : a (B*s*r*q)=B*s*r*q)
    (hd : 9*q+1=shift q) (ht : shift q=T*shift r) :
    ∃ K z, 0 < K ∧ K%100=1 ∧ B*s*r=K*shift q+1 ∧
      K*T=9000*a B*shift s+9000*s+900+z ∧ K*T < B*s ∧ z*shift r=900*r+99+K ∧
      90 < z ∧ z%100=T%100 ∧ (1000 ∣ T → z%1000=100) ∧ (z%3=2 ↔ B%3=0) ∧
      8100000*(a B+1) < B*z ∧ squareTest B (a B) z (shift s) (shift q) T := by
  have hb (x : ℕ) (hx : x ∈ (B*s).primeFactors) : x < r := by
    have hxp := Nat.prime_of_mem_primeFactors hx
    rcases hxp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with h|h
    · exact (hmax _ (Nat.mem_primeFactors.mpr ⟨hxp,h,by omega⟩)).trans hsr
    exact ((Nat.prime_dvd_prime_iff_eq hxp hs).mp h).trans_lt hsr
  obtain ⟨K,z,hK,hk,h₁,hv,hlt,hr',hz,hz',ht'⟩ :=
    carry (hB.trans (Nat.le_mul_of_pos_right _ hs.pos)) hr hq hl hrq hb ha hd ht
  have he := master h₁ hv hr' ht
  have hA : a (B*s)=10*a B*shift s+10*s+1 := by
    rw [append_prime hB hs hmax]; ring
  have hT : 0<T := Nat.pos_of_mul_pos_right (ht ▸ shift_pos q : 0<T*shift r)
  refine ⟨K,z,hK,hk,h₁,?_,hlt,hr',hz,hz',?_,?_,minProduct (lt_shift s) hT he hA,
    quadratic he hA⟩
  · rw [hv,hA]; ring
  · intro h
    rw [ht' h,hA,mul_assoc]
    omega
  · apply mod_three (A := a (B*s)) hs hr hs' hsr
    rw [h₁,ht,← mul_assoc,hv]

end DecimalFixedPoint.Ones
