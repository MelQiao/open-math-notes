import TwoPrimes
import Reduction

/-!
# Three primes, with a repeated penultimate prime

The bound on the cofactor is independent of the length of the final prime.
-/

namespace DecimalFixedPoint
open OeisA67599

namespace Triple

variable {p r u v : ℕ}

private theorem one (hp : 2 ≤ p) (hu : 1 ≤ u) : shift u ≤ 10*p^(u-1) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [shift_digit (by decide) (by decide)]
    simp
  exact (Weight.exp_cover (.inl rfl) hp h).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem huge (hp : 2 ≤ p) (hu : 100 ≤ u) : shift u ≤ 10*p^(u-20) := by
  have h : u ≤ 2^(u-20) := by
    induction u,hu using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
      rw [show u+1-20=u-20+1 by omega,pow_succ]
      omega
  exact (shift_le (by omega)).trans
    (Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_left hp _)))

private theorem cut (h : p^u * r^v ≤ 2000*(p*r)*shift u*shift v)
    (hp : 2 ≤ p) (hr : 2 ≤ r) {i j : ℕ} (hi : i+1 ≤ u) (hj : j+1 ≤ v)
    (hu : shift u ≤ 10*p^(u-(i+1))) (hv : shift v ≤ 10*r^(v-(j+1))) :
    p^i*r^j ≤ 200000 := by
  apply Nat.le_of_mul_le_mul_right _
    (show 0 < (p*r)*p^(u-(i+1))*r^(v-(j+1)) by positivity)
  calc
    _ = p^(u-(i+1))*p^(i+1) * (r^(v-(j+1))*r^(j+1)) := by ring
    _ = p^u*r^v := by rw [Nat.pow_sub_mul_pow _ hi,Nat.pow_sub_mul_pow _ hj]
    _ ≤ 2000*(p*r)*shift u*shift v := h
    _ ≤ 2000*(p*r)*(10*p^(u-(i+1)))*(10*r^(v-(j+1))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hv
    _ = _ := by ring

private theorem exceptional (hp : 2 ≤ p) (hr : r.Prime) (hlt : p < r) (hb : r ≤ 200000)
    (h : p*r^2 ≤ 100*(((p*10+1) * shift r + r)*10+2)+10) :
    p*r^2 < 10^14 := by
  have size (k : ℕ) (hk : r < 10^k) : shift r ≤ 10^k :=
    Nat.pow_le_pow_right (by decide)
      ((Nat.digits_length_le_iff (b := 10) (k := k) (by decide) r).mpr hk)
  by_cases hsmall : r < 100000
  · have h' := Nat.mul_le_mul (show p*10+1 ≤ 999991 by omega) (size 5 hsmall)
    omega
  have hr' : r ≠ 100000 := by
    intro h'
    have hdiv : 2 ∣ r := ⟨50000, h'⟩
    have := hr.eq_one_or_self_of_dvd _ hdiv
    omega
  have h₁ := Nat.mul_le_mul_left (p*10+1) (size 6 (by omega))
  have h₂ := Nat.mul_le_mul_left p
    (Nat.pow_le_pow_left (show 100001 ≤ r by omega) 2)
  omega

theorem shape (hp : p.Prime) (hr : r.Prime) (hlt : p < r) (hu : 1 ≤ u) (hv : 2 ≤ v)
    (hh : p^u*r^v ≤ 100*a (p^u*r^v)+10) :
    p^u*r^v ≤ 2000*(p*r)*shift u*shift v ∧ u < 100 ∧ v < 100 ∧
      (p*r ≤ 200000 ∨ (u = 1 ∧ v = 2)) := by
  rw [encode_pair hp hr hlt hu (by omega : 1 ≤ v)] at hh
  change p^u*r^v ≤ 100*(((p*shift u+u)*shift r+r)*shift v+v)+10 at hh
  have hp' := hp.two_le
  have hr' := hr.two_le
  have h : p^u*r^v ≤ 2000*(p*r)*shift u*shift v := by
    have step (x y : ℕ) : x*shift y+y+1 ≤ (x+1)*shift y := by
      rw [Nat.succ_mul]
      have := lt_shift y
      omega
    have hu' := (step p u).trans (Nat.mul_le_mul_right _ (show p+1 ≤ 2*p by omega))
    have hr'' := (step _ r).trans (Nat.mul_le_mul hu' (shift_le hr.pos))
    have hv' := (step _ v).trans (Nat.mul_le_mul_right _ hr'')
    rw [show 2000*(p*r)*shift u*shift v = 100*(2*p*shift u*(10*r)*shift v) by ring]
    omega
  have main := @cut p r u v h hp' hr'
  have hrl := one hr' (by omega : 1 ≤ v)
  have hpl := one hp' hu
  have hu100 : u < 100 := by
    by_contra! hbig
    have ht := main (i := 19) (j := 0) (by omega) (by omega) (huge hp' hbig) hrl
    rw [pow_zero,mul_one] at ht
    have := Nat.pow_le_pow_left hp' 19
    omega
  have hv100 : v < 100 := by
    by_contra! hbig
    have ht := main (i := 0) (j := 19) hu (by omega) hpl (huge hr' hbig)
    rw [pow_zero,one_mul] at ht
    have := Nat.pow_le_pow_left hr' 19
    omega
  refine ⟨h,hu100,hv100,?_⟩
  rcases hu.eq_or_lt with h' | h'
  · rcases hv.eq_or_lt with h'' | h''
    · exact Or.inr ⟨h'.symm,h''.symm⟩
    have hf := main (i := 0) (j := 2) hu h'' hpl (Weight.exp_cover (.inr rfl) hr' h'')
    rw [pow_zero,one_mul,pow_two] at hf
    exact Or.inl ((Nat.mul_le_mul_right _ hlt.le).trans hf)
  have hf := main (i := 1) (j := 1) h' hv (Weight.exp_cover (.inl rfl) hp' h')
    (Weight.exp_cover (.inl rfl) hr' hv)
  simpa only [pow_one] using Or.inl (b := u=1 ∧ v=2) hf

theorem bound (hp : p.Prime) (hr : r.Prime) (hlt : p < r) (hu : 1 ≤ u) (hv : 2 ≤ v)
    (hh : p^u*r^v ≤ 100*a (p^u*r^v)+10) : p^u*r^v < 10^14 := by
  obtain ⟨h,hu100,hv100,hb⟩ := shape hp hr hlt hu hv hh
  rw [encode_pair hp hr hlt hu (by omega : 1 ≤ v)] at hh
  change p^u*r^v ≤ 100*(((p*shift u+u)*shift r+r)*shift v+v)+10 at hh
  have hp' := hp.two_le
  have hr' := hr.two_le
  have main := @cut p r u v h hp' hr'
  have hpl := one hp' hu
  rcases hb with hb | ⟨rfl,rfl⟩
  · have hv' := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2000 hb)
      (shift_le_hundred hu100)) (shift_le_hundred hv100)
    omega
  · have hf := main (i := 0) (j := 1) hu hv hpl (Weight.exp_cover (.inl rfl) hr' hv)
    simp only [pow_zero,one_mul,pow_one] at hf
    rw [pow_one,shift_digit (by decide : 0 < 1) (by decide),
      shift_digit (by decide : 0 < 2) (by decide)] at hh
    rw [pow_one]
    exact exceptional hp' hr hlt hf hh

/-- The number that must factor when the last two primes are singletons.
Its value only depends on the earlier cofactor and the two widths. -/
def target (m R Q : ℕ) : ℕ := m*(100*a m*R*Q + 10*Q+1)+1000*Q

private theorem expand {x y Q : ℕ} (hx : 10 ≤ x) (hy : 100*Q ≤ y) :
    (x-10)*(y-100*Q) + (100*Q*x+10*y) = x*y + 1000*Q := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hy
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  ring

private theorem prime_lt {m r q : ℕ} (hmax : ∀ p ∈ m.primeFactors, p < r)
    (hr : r.Prime) (hlt : r < q) (x : ℕ) (hx : x ∈ (m*r).primeFactors) : x < q := by
  have hx' := Nat.prime_of_mem_primeFactors hx
  have hn := (Nat.mem_primeFactors.mp hx).2.2
  rcases hx'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with h | h
  · exact lt_trans (hmax x (Nat.mem_primeFactors.mpr ⟨hx',h,left_ne_zero_of_mul hn⟩)) hlt
  · exact ((Nat.prime_dvd_prime_iff_eq hx' hr).mp h).trans_lt hlt

theorem two_last_iff {m r q : ℕ} (hm : 2 ≤ m) (hr : r.Prime) (hq : q.Prime)
    (hlt : r < q) (hmax : ∀ p ∈ m.primeFactors, p < r) :
    a (m*r*q) = m*r*q ↔ (m*r-10)*(m*q-100*shift q) = target m (shift r) (shift q) := by
  have hmr := hm.trans (Nat.le_mul_of_pos_right m hr.pos)
  have he : a (m*r*q) = 100*a m*shift r*shift q + 10*shift q+1+
      100*r*shift q+10*q := by
    rw [append_prime hmr hq (prime_lt hmax hr hlt),append_prime hm hr hmax]
    ring
  have hlo : 0 < target m (shift r) (shift q) := by
    unfold target
    have := shift_pos q
    positivity
  have h (hx : 10 ≤ m*r) (hy : 100*shift q ≤ m*q) :
      m*a (m*r*q)+(m*r-10)*(m*q-100*shift q) = m*(m*r*q)+target m (shift r) (shift q) := by
    rw [he]
    calc
      _ = m*(100*a m*shift r*shift q+10*shift q+1)+
          ((m*r-10)*(m*q-100*shift q)+(100*shift q*(m*r)+10*(m*q))) := by ring
      _ = _ := by rw [expand hx hy,target]; ring
  constructor
  · intro hf
    have hx : 10 ≤ m*r := by
      apply Nat.le_of_mul_le_mul_right _ hq.pos
      omega
    have hy : 100*shift q ≤ m*q := by
      apply Nat.le_of_mul_le_mul_right _ hr.pos
      rw [mul_right_comm, mul_right_comm m q]
      omega
    have hrw := h hx hy
    rw [hf] at hrw
    exact Nat.add_left_cancel hrw
  · intro hf
    rw [← hf] at hlo
    have hx : 10 ≤ m*r := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h.le,zero_mul] at hlo
      omega
    have hy : 100*shift q ≤ m*q := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h.le,mul_zero] at hlo
      omega
    have hrw := h hx hy
    rw [hf] at hrw
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_right_cancel hrw)

/-- In the three-prime case with two final singletons, the leading
prime power is small even when the other primes are arbitrarily long. -/
theorem first_power {p r q u : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) (hu : 1 ≤ u)
    (ha : a (p^u*r*q) = p^u*r*q) :
    2 ≤ u ∧ u < 100 ∧ p < 100000 ∧ 100*(p*shift u+u)+100 < p^u ∧
      p^u ≤ 10000*(p*shift u+u)+1110 ∧ p^u < 10^10 := by
  have hpe := hp.two_le
  have hm : 2 ≤ p^u := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hmr := hm.trans (Nat.le_mul_of_pos_right _ hr.pos)
  have hmax (x : ℕ) (hx : x ∈ (p^u).primeFactors) : x < r := by
    have hx' := Nat.prime_of_mem_primeFactors hx
    have := (Nat.prime_dvd_prime_iff_eq hx' hp).mp
      (hx'.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hx))
    omega
  have h := prefix_range hq ((last_prime_iff hmr hq (prime_lt hmax hr hrq)).mp ha)
  have hen := encode_pair hp hr hpr hu (by decide : 1 ≤ 1)
  rw [pow_one] at hen
  change a (p^u*r) = ((p*shift u+u)*shift r+r)*shift 1+1 at hen
  rw [hen,shift_digit (by decide : 0<1) (by decide)] at h
  have lo : 100*(p*shift u+u)+100 < p^u := by
    apply Nat.lt_of_mul_lt_mul_right (a := r)
    have := Nat.mul_le_mul_left (p*shift u+u) (lt_shift r).le
    rw [add_mul,mul_assoc]
    omega
  have hi : p^u ≤ 10000*(p*shift u+u)+1110 := by
    apply Nat.le_of_mul_le_mul_right _ hr.pos
    have ht := Nat.mul_le_mul_left (p*shift u+u) (shift_le hr.pos)
    have hr' := hr.pos
    rw [mul_left_comm] at ht
    rw [add_mul,mul_assoc]
    omega
  have h2 : 2 ≤ u := by
    by_contra! h
    rw [show u=1 by omega,shift_digit (by decide : 0<1) (by decide),pow_one] at lo
    omega
  have hb : p^u*r^1 ≤ 2000*(p*r)*shift u*shift 1 := by
    have h₀ := lt_shift u
    have h₁ := Nat.mul_le_mul_right (shift u) (show 1 ≤ p by omega)
    rw [one_mul] at h₁
    have h₂ : p^u ≤ 20000*p*shift u := by rw [mul_assoc]; omega
    rw [pow_one,shift_digit (by decide : 0<1) (by decide)]
    exact (Nat.mul_le_mul_right r h₂).trans (by ring_nf; exact le_rfl)
  have hmain := @cut p r u 1 hb hpe hr.two_le
  have hone := one hr.two_le (by decide : 1 ≤ 1)
  have h100 : u < 100 := by
    by_contra! hbig
    have ht := hmain (i := 19) (j := 0) (by omega) (by decide) (huge hpe hbig) hone
    rw [pow_zero,mul_one] at ht
    have := Nat.pow_le_pow_left hpe 19
    omega
  suffices hx : p < 100000 ∧ p^u < 10^10 from ⟨h2,h100,hx.1,lo,hi,hx.2⟩
  rcases h2.eq_or_lt with h2 | h3
  · subst u
    rw [shift_digit (by decide : 0 < 2) (by decide)] at hi
    have hpl : p < 100000 := by
      by_contra! hh
      have hlarge : 100001 ≤ p := by
        by_contra! hs
        have := hp.eq_one_or_self_of_dvd 2 ⟨50000,by omega⟩
        omega
      have := Nat.mul_le_mul_left p hlarge
      rw [pow_two] at hi
      omega
    exact ⟨hpl,(Nat.pow_le_pow_left (show p ≤ 99999 by omega) 2).trans_lt (by decide)⟩
  have ht := hmain (i := 2) (j := 0) h3 (by decide) (Weight.exp_cover (.inr rfl) hpe h3) hone
  rw [pow_zero,mul_one] at ht
  have hpl : p < 448 := by
    by_contra! hlf
    have := Nat.pow_le_pow_left hlf 2
    omega
  have := Nat.mul_le_mul (show p ≤ 447 by omega) (shift_le_hundred h100)
  omega

end Triple

theorem three_prefix_lt {p r q u v : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p < r) (hrq : r < q) (hu : 1 ≤ u) (hv : 2 ≤ v)
    (ha : a (p^u*r^v*q) = p^u*r^v*q) : p^u*r^v < 10^14 := by
  have hm : 2 ≤ p^u*r^v :=
    (hp.two_le.trans (Nat.le_self_pow (by omega : u ≠ 0) p)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hr.pos _))
  have hmax (x : ℕ) (hx : x ∈ (p^u*r^v).primeFactors) : x < q := by
    have hx' := Nat.prime_of_mem_primeFactors hx
    rcases hx'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hx' hp).mp (hx'.dvd_of_dvd_pow h)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hx' hr).mp (hx'.dvd_of_dvd_pow h)
      omega
  exact Triple.bound hp hr hpr hu hv (prefix_range hq ((last_prime_iff hm hq hmax).mp ha)).2

end DecimalFixedPoint
