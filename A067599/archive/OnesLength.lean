import Ones

/-! # The possible decimal lengths of a repunit prime -/

namespace DecimalFixedPoint.Ones

variable {q t : ℕ}

theorem length_prime (hq : q.Prime) (hd : 9*q+1=10^t) : t.Prime := by
  have hq' := hq.two_le
  refine Nat.prime_def_lt'.mpr ⟨?_,?_⟩
  · by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<10) (show t≤1 by omega)
    omega
  intro m hm hl hm'
  have hm₀ := Nat.pow_le_pow_right (by decide : 0<10) hm
  have hu : 10^m-1 < q := by
    have h := Nat.pow_le_pow_right (by decide : 0<10) hl
    rw [pow_succ] at h
    omega
  have hv : 10^m-1 ∣ 9*q := by
    have hh : 1 ≡ 10^m [MOD 10^m-1] := (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)
    obtain ⟨j,hj⟩ := hm'
    have hh' := hh.pow j
    rw [one_pow,← pow_mul,← hj,← hd] at hh'
    simpa only [Nat.add_sub_cancel] using (Nat.modEq_iff_dvd' (by omega)).mp hh'
  have := (Nat.coprime_of_lt_prime (by omega) hu hq).symm.dvd_of_dvd_mul_right hv
  have := Nat.le_of_dvd (by decide : 0<9) this
  omega

private def factor (t : ℕ) :=
  if t=29 then 3191 else if t=31 then 2791 else if t=37 then 2028119 else
  if t=41 then 83 else 173

theorem short_lengths (hq : q.Prime) (hd : 9*q+1=10^t) (h₀ : 19 ≤ t) (ht : t < 45) :
    t=19 ∨ t=23 := by
  have hc : ∀ j : Fin 45, 19 ≤ j.val → j.val.Prime → j.val ≠ 19 → j.val ≠ 23 →
      let x := (10^j.val-1)/9
      1 < factor j.val ∧ factor j.val < x ∧ factor j.val ∣ x := by decide +kernel
  by_contra! h
  have hx := hc ⟨_,ht⟩ h₀ (length_prime hq hd) h.1 h.2
  change 1 < factor t ∧ factor t < (10^t-1)/9 ∧ factor t ∣ (10^t-1)/9 at hx
  rw [show (10^t-1)/9=q by omega] at hx
  rcases hq.eq_one_or_self_of_dvd _ hx.2.2 with h'|h' <;> omega

end DecimalFixedPoint.Ones
