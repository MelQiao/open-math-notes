import CodeNorm
import LowSquare
import TripleTail

/-! # Repeated exponents at either of the last two primes -/

namespace DecimalFixedPoint.LowLast

open OeisA67599

variable {M p q i j v e u b c L : ℕ}

theorem append (hm : 1 ≤ M) (hp : p.Prime) (hv : 1 ≤ v)
    (hmax : ∀ z ∈ M.primeFactors, z < p) :
    a (M*p^v)=(a M*shift p+p)*shift v+v := by
  rcases hm.eq_or_lt with h|h
  · subst M
    have h₂ := hp.two_le.trans (Nat.le_self_pow (by omega : v ≠ 0) p)
    rw [one_mul,show a 1=0 by decide,zero_mul,zero_add]
    rw [a,if_neg (not_lt.mpr h₂)]
    simp [hp.primeFactorsList_pow,
      List.replicate_dedup (by omega : v≠0),concatenateNats,shift]
  exact append_power h hp hv hmax

private theorem block (he : a (M*p^v)=(a M*shift p+p)*shift v+v) :
    a (M*p^v)+1 ≤ (a M+1)*shift p*shift v := by
  have h : (a M*shift p+p+1)*shift v ≤ (a M+1)*shift p*shift v := by
    apply Nat.mul_le_mul_right
    rw [add_mul,one_mul]
    have := lt_shift p
    omega
  rw [add_mul,one_mul] at h
  have := lt_shift v
  omega

theorem regular (hp : 2≤p) (hv : 1≤v) : shift p*shift v ≤ 100*p^v := by
  have h : shift v ≤ 10*p^(v-1) := by
    by_cases hh : v=1
    · subst v; rw [Nat.sub_self,pow_zero]; decide
    exact (Weight.exp_cover (.inl rfl) hp (show 2≤v by omega)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  calc
    _ ≤ 10*p*(10*p^(v-1)) := Nat.mul_le_mul (shift_le (by omega)) h
    _ = 100*(p^(v-1)*p) := by ring
    _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hv]

theorem last_multiple (hm : 1≤M) (hp : p.Prime) (hq : q.Prime)
    (hv : 1≤v) (he : 2≤e) (hmax : ∀ z ∈ M.primeFactors, z < p)
    (hmax' : ∀ z ∈ (M*p^v).primeFactors, z < q)
    (ha : a (M*p^v*q^e)=M*p^v*q^e) :
    M*shift q ≤ 10^5*(a M+1) := by
  have h₁ := block (append hm hp hv hmax)
  have h₂ := block (append (hm.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)))
    hq (by omega : 1≤e) hmax')
  rw [ha] at h₂
  have hu : shift q*shift e ≤ 100*q^(e-1) := by
    calc
      _ ≤ 10*q*(10*q^(e-2)) := Nat.mul_le_mul (shift_le hq.pos)
        (Weight.exp_cover (.inl rfl) hq.two_le he)
      _ = 100*(q^(e-2)*q) := by ring
      _ = _ := by rw [← pow_succ,show e-2+1=e-1 by omega]
  have ht : M*q ≤ 10000*(a M+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos hp.pos v) (pow_pos hq.pos (e-1)))
    calc
      _ = M*p^v*q^e := by
        conv => rhs; rw [show e=e-1+1 by omega,pow_succ]
        ring
      _ ≤ _ := by
        have hx := Nat.mul_le_mul_left (a M+1) (regular hp.two_le hv)
        rw [← mul_assoc] at hx
        have hh := Nat.mul_le_mul (h₁.trans hx) hu
        rw [← mul_assoc] at hh
        exact (Nat.le_add_right _ 1).trans (h₂.trans (hh.trans (le_of_eq (by ring))))
  have hh := Nat.mul_le_mul_left M (shift_le hq.pos)
  rw [mul_left_comm M] at hh
  omega

theorem repeated_prefix (hp : p.Prime) (hv : 2≤v)
    (he : a (M*p^v)=(a M*shift p+p)*shift v+v)
    (h : M*p^v ≤ 100*a (M*p^v)+10) :
    M*(M*p^v) ≤ 10^8*(a M+1)^2 := by
  have hx := block he
  have hl : M*p^v ≤ 100*((a M+1)*shift p*shift v) := by omega
  have h₁ := Nat.pow_le_pow_left hl 2
  rw [mul_pow 100,mul_pow _ (shift v),mul_pow _ (shift p)] at h₁
  have h₂ := Nat.mul_le_mul_left (100^2) (Nat.mul_le_mul
    (Nat.mul_le_mul_left ((a M+1)^2) (Nat.pow_le_pow_left (shift_le hp.pos) 2))
    (CodeNorm.power_width hp.two_le hv))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos v)
  calc
    _ = (M*p^v)^2 := by ring
    _ ≤ _ := h₁.trans h₂
    _ = 10^8*(a M+1)^2 * (p^(v-2)*p^2) := by ring
    _ = _ := by rw [Nat.pow_sub_mul_pow _ hv]

end DecimalFixedPoint.LowLast
