import TinyShape

/-! # Small ranges for every possible coding of a genuine short cofactor -/

namespace DecimalFixedPoint.Tiny

open OeisA67599 Progression Tri

variable {m p u r v d : ℕ}

def one (p u : ℕ) := p*(if u < 10 then 10 else 100)+u

private theorem prime_bounds (h : (10:ℕ).Coprime m) (hp : p.Prime) (hpm : p ∣ m) :
    3 ≤ p ∧ p ≠ 5 := by
  have hc := Nat.Coprime.of_dvd_right hpm h
  have h₀ := hp.two_le
  have h₁ : p ≠ 2 := by rintro rfl;exact (by decide : ¬(10:ℕ).Coprime 2) hc
  have h₂ : p ≠ 5 := by rintro rfl;exact (by decide : ¬(10:ℕ).Coprime 5) hc
  omega

private theorem cap (hp : 3 ≤ p) (h : p^u < 1000010) : u ≤ 12 := by
  by_contra! hh
  have ht := (Nat.pow_le_pow_left hp 13).trans
    (Nat.pow_le_pow_right (by omega : 0 < p) (show 13 ≤ u from hh))
  omega

theorem cases (hm : 2 ≤ m) (hl : 10*a m < m-10) (hd : fits m d) (hb : m-10 < 10^6) :
    (∃ p u, p.Prime ∧ 3 ≤ p ∧ p ≤ 1000 ∧ p ≠ 5 ∧ 2 ≤ u ∧ u ≤ 12 ∧
      m = p^u ∧ a m = one p u) ∨
    ∃ p u r v, (p = 3 ∨ p = 7) ∧ 1 ≤ u ∧ u ≤ 12 ∧ r.Prime ∧ p < r ∧ 7 ≤ r ∧ r < 100 ∧
      1 ≤ v ∧ v ≤ 7 ∧ m = p^u*r^v ∧ 10*a m = coeff p u r v := by
  have h₀ : (10:ℕ).Coprime m := by
    exact ((Nat.coprime_sub_self_right (by omega : 10 ≤ m)).mp (coprime hd))
  have h₁ : m < 1000010 := by omega
  rcases shape hm (by omega) with ⟨p,u,hp,hu,he,ha⟩|⟨p,u,r,v,hp,hu,hr,hv,hpr,he,ha⟩
  · obtain ⟨hp₁,hp₂⟩ := prime_bounds h₀ hp (by rw [he];exact dvd_pow_self _ (show u ≠ 0 by omega))
    have hu' := cap hp₁ (by omega : p^u < 1000010)
    have hu₀ : 2 ≤ u := by
      by_contra! h
      rw [show u = 1 by omega,pow_one] at he
      rw [show u = 1 by omega,shift_digit (by decide) (by decide)] at ha
      omega
    have hp' : p ≤ 1000 := by
      by_contra! h
      have := (Nat.pow_le_pow_left (show 1001 ≤ p from h) 2).trans
        (Nat.pow_le_pow_right hp.pos hu₀)
      omega
    exact .inl ⟨p,u,hp,hp₁,hp',hp₂,hu₀,hu',he,
      by rw [one,exp_eq hu (by omega)];exact ha⟩
  obtain ⟨hp₁,hp₂⟩ := prime_bounds h₀ hp (by
    rw [he];exact dvd_mul_of_dvd_left (dvd_pow_self _ (show u ≠ 0 by omega)) _)
  obtain ⟨_,hr₂⟩ := prime_bounds h₀ hr (by
    rw [he];exact dvd_mul_of_dvd_right (dvd_pow_self _ (show v ≠ 0 by omega)) _)
  have hr₁ : 7 ≤ r := by
    by_contra! h
    interval_cases r <;> first | omega | (revert hr;decide)
  have hu' : u ≤ 12 := cap hp₁ ((Nat.le_mul_of_pos_right _ (pow_pos hr.pos v)).trans_lt (by omega))
  have hv' : v ≤ 7 := by
    by_contra! h
    have := ((Nat.pow_le_pow_left hr₁ 8).trans (Nat.pow_le_pow_right hr.pos h)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos hp.pos u))
    omega
  have h₂ : p*10*shift r*10 ≤ a m := by
    have huw : 10 ≤ shift u := Nat.le_of_dvd (shift_pos _) (Tail.shift_dvd hu)
    rw [ha,shift_digit hv (by omega)]
    have hi := Nat.mul_le_mul_right (shift r) (Nat.mul_le_mul_left p huw)
    rw [add_mul _ _ (shift r)]
    omega
  have hr₀ : r < 100 := by
    by_contra! h
    have h₃ : 1000 ≤ shift r := Nat.pow_le_pow_right (by decide : 0 < 10)
      ((Nat.lt_digits_length_iff (b:=10) (k:=2) (by decide) r).mpr h)
    have := Nat.mul_le_mul_right 10 (Nat.mul_le_mul (Nat.mul_le_mul_right 10 hp₁) h₃)
    omega
  have hp₀ : p < 10 := by
    by_contra! h
    have h₃ : 100 ≤ shift r := Nat.pow_le_pow_right (by decide : 0 < 10)
      ((Nat.lt_digits_length_iff (b:=10) (k:=1) (by decide) r).mpr (by omega))
    have := Nat.mul_le_mul_right 10 (Nat.mul_le_mul (Nat.mul_le_mul_right 10 h) h₃)
    omega
  have h₃ : p = 3 ∨ p = 7 := by
    by_contra! h
    interval_cases p <;> first | omega | (revert hp;decide)
  refine .inr ⟨p,u,r,v,h₃,hu,hu',hr,hpr,hr₁,hr₀,hv,hv',he,?_⟩
  rw [coeff,exp_eq hu (by omega),scale_eq hr.pos (by omega),ha,shift_digit hv (by omega)]

end DecimalFixedPoint.Tiny

