import Ones
import UniformRoot

/-! # A repunit at the end forces a large earlier prefix -/

namespace DecimalFixedPoint.Ones

open OeisA67599

variable {p u v M r q : ℕ}

private theorem product {A R T K : ℕ} (ha : A ≤ 1000000) (hr : r < R)
    (hR : 100 < R) (hq : 9*q+1=T*R) (h₂ : K*q=100*A*R+100*r+11)
    (ht : 0 < T) : K*T ≤ 920000000 := by
  have he : K*T*R=900*A*R+900*r+99+K := by
    linear_combination 9*h₂ - K*hq
  have hb := Nat.mul_le_mul_right R ha
  have hK : K ≤ K*T := Nat.le_mul_of_pos_right _ ht
  by_contra! h
  nlinarith only [he,hb,hK,hr,hR,h]

theorem prefix_size (hm : 2 ≤ M) (hr : r.Prime) (hq : q.Prime) (hl : 11 < q)
    (hrq : r < q) (hmax : ∀ x ∈ M.primeFactors, x < r) (ha : a (M*r*q)=M*r*q)
    (hd : 9*q+1=shift q) : 10^10 ≤ M ∨ 1000000 < a M := by
  have hb (x : ℕ) (hx : x ∈ (M*r).primeFactors) : x < q := by
    have hxp := Nat.prime_of_mem_primeFactors hx
    rcases hxp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with h|h
    · exact (hmax _ (Nat.mem_primeFactors.mpr ⟨hxp,h,by omega⟩)).trans hrq
    exact ((Nat.prime_dvd_prime_iff_eq hxp hr).mp h).trans_lt hrq
  obtain ⟨K,hK,h₁,h₂⟩ := cofactor (hm.trans (Nat.le_mul_of_pos_right M hr.pos)) hq hb ha hd
  rw [append_prime hm hr hmax] at h₂
  have he : K*q=100*a M*shift r+100*r+11 := by linear_combination h₂
  by_contra! h
  obtain ⟨hM,hA⟩ := h
  have hq' := long hq hl hd
  have hR : 100 < shift r := by
    by_contra! hx
    have hx' := Nat.mul_le_mul hM.le ((lt_shift r).le.trans hx)
    have hh := Nat.le_mul_of_pos_left (shift q) hK
    omega
  let i := (Nat.digits 10 q).length-(Nat.digits 10 r).length
  have hq'' : shift q=10^i*shift r := by
    unfold shift i
    rw [← pow_add,Nat.sub_add_cancel (Uniform.shift_mono hrq.le)]
  rw [hq''] at h₁ hd hq'
  have h₃ := product hA (lt_shift r) hR hd he (by positivity)
  have h₄ := leading_bound hK h₁ he hd
  have h₅ := Nat.mul_le_mul (Nat.add_le_add_right hM.le 9) (Nat.add_le_add_right h₃ 100)
  omega

private theorem small_code (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (hu : 1 ≤ u) (hp' : p < 100000) (hu' : u < 100) (hm : p^u < 10^10) :
    a (p^u) ≤ 1000000 := by
  have hmax (x : ℕ) (hx : x ∈ (p^u).primeFactors) : x < r := by
    rw [Nat.primeFactors_pow p (by omega),hp.primeFactors] at hx
    exact (Finset.mem_singleton.mp hx).trans_lt hpr
  have hc : a (p^u)=p*shift u+u := by
    have hv := encode_pair hp hr hpr hu (by decide : 1≤1)
    rw [pow_one,append_prime (hp.two_le.trans (Nat.le_self_pow (by omega) _)) hr hmax] at hv
    change (a (p^u)*shift r+r)*10+1=((p*shift u+u)*shift r+r)*shift 1+1 at hv
    rw [shift_digit (by decide : 0<1) (by decide)] at hv
    apply Nat.eq_of_mul_eq_mul_right (shift_pos r)
    omega
  rw [hc]
  by_cases h : u < 10
  · rw [shift_digit hu h]
    omega
  have ht : p < 10 := by
    by_contra! h'
    exact hm.not_ge ((Nat.pow_le_pow_left h' 10).trans
      (Nat.pow_le_pow_right hp.pos (by omega)))
  have := Nat.mul_le_mul ht.le (shift_le hu)
  omega

theorem three (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hl : 11 < q)
    (hpr : p < r) (hrq : r < q) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ha : a (p^u*r^v*q)=p^u*r^v*q) : 9*q+1 ≠ shift q := by
  intro hd
  have hm := hp.two_le.trans (Nat.le_self_pow (by omega : u ≠ 0) p)
  rcases hv.eq_or_lt with h|h
  · rw [← h,pow_one] at ha
    have hmax (x : ℕ) (hx : x ∈ (p^u).primeFactors) : x < r := by
      rw [Nat.primeFactors_pow p (by omega),hp.primeFactors] at hx
      exact (Finset.mem_singleton.mp hx).trans_lt hpr
    obtain ⟨_,hu',hp',_,_,hm'⟩ := Triple.first_power hp hr hq hpr hrq hu ha
    exact (prefix_size hm hr hq hl hrq hmax ha hd).elim hm'.not_ge
      (small_code hp hr hpr hu hp' hu' hm').not_gt
  have hmax (x : ℕ) (hx : x ∈ (p^u*r^v).primeFactors) : x < q := by
    have hxp := Nat.prime_of_mem_primeFactors hx
    rcases hxp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with h'|h'
    · exact ((Nat.prime_dvd_prime_iff_eq hxp hp).mp
        (hxp.dvd_of_dvd_pow h')).trans_lt (hpr.trans hrq)
    exact ((Nat.prime_dvd_prime_iff_eq hxp hr).mp (hxp.dvd_of_dvd_pow h')).trans_lt hrq
  have h₀ := hm.trans (Nat.le_mul_of_pos_right _ (pow_pos hr.pos v))
  obtain ⟨k,hk,h₁,_⟩ := cofactor h₀ hq hmax ha hd
  have hm' := three_prefix_lt hp hr hq hpr hrq hu h ha
  have hq' := (long hq hl hd).trans (Nat.le_mul_of_pos_left _ hk)
  omega

end DecimalFixedPoint.Ones
