import PeriodLift

/-!
# Short relations between a coefficient and a decimal power

A divisor of A * 10^D + 1 satisfies 10^D = -1/A. Two nearby points in
the exponent lattice cannot give the same residue class modulo a period:
the resulting congruence has representatives too small to differ.
-/

namespace DecimalFixedPoint.PowerOrder

variable {A D f h x y j : ℕ}

/-- The hypothesis excludes a power of ten, including 1. -/
theorem independent (ha : ∀ r : ℕ, A ≠ 10^r) (hj : j ≠ 0) (i : ℕ) :
    A^j ≠ 10^i := by
  intro he
  have he' := congrArg (fun v : ℕ => v.factorization 2) he
  have ht : Nat.factorization 10 2 = 1 := by decide +kernel
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,ht,mul_one] at he'
  rw [← he',mul_comm,pow_mul] at he
  exact ha _ (Nat.pow_left_injective hj he)

private theorem signs {u : ℕ} (hneg : u+1 ≡ 0 [MOD f]) (j : ℕ) :
    u^j ≡ 1 [MOD f] ∨ u^j + 1 ≡ 0 [MOD f] := by
  induction j with
  | zero => left; rw [pow_zero]
  | succ j ih =>
    rw [pow_succ]
    rcases ih with he|he
    · right
      exact (((he.mul_right u).add_right 1).trans (by simpa only [one_mul] using hneg))
    left
    apply Nat.ModEq.add_right_cancel' u
    have hv := he.mul_right u
    rw [add_mul,one_mul,zero_mul] at hv
    exact hv.trans (by rw [add_comm];exact hneg.symm)

theorem small_common {c : ℕ} (ha : ∀ r : ℕ, A ≠ 10^r) (hd : f ∣ A*10^D+1)
    (hco : f.Coprime c) (hx : c ∣ 10^x) (hy : c ∣ 10^y*A^j)
    (hl : 10^x+10^y*A^j < f*c)
    (he : 10^(x+D*j) ≡ 10^y [MOD f]) : j = 0 ∧ x = y := by
  have hc := he.mul_right (A^j)
  rw [pow_add,mul_assoc,pow_mul,← mul_pow,mul_comm (10^D)] at hc
  rcases signs (Nat.modEq_zero_iff_dvd.mpr hd) j with hs|hs
  · have ht := (hs.mul_left (10^x)).symm.trans hc
    rw [mul_one] at ht
    have ht' := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨ht,(Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm⟩
    have eq := ht'.eq_of_lt_of_lt ((Nat.le_add_right _ _).trans_lt hl)
      ((Nat.le_add_left _ _).trans_lt hl)
    by_cases hj : j = 0
    · rw [hj,pow_zero,mul_one] at eq
      exact ⟨hj,Nat.pow_right_injective (by decide : 2 ≤ 10) eq⟩
    have hy : y ≤ x := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
      have ht' : 0 < A^j := Nat.pos_of_dvd_of_pos (eq ▸ dvd_mul_left _ _) (by positivity : 0 < 10^x)
      exact (Nat.le_mul_of_pos_right _ ht').trans eq.ge
    have hu : 10^(x-y)*10^y=10^x := by rw [← pow_add,Nat.sub_add_cancel hy]
    apply (independent ha hj (x-y) _).elim
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 10^y)
      (eq.symm.trans (by rw [mul_comm];exact hu.symm))
  · have ht := hs.mul_left (10^x)
    rw [mul_add,mul_one,mul_zero] at ht
    have hh := (hc.symm.add_right (10^x)).trans ht
    rw [add_comm] at hh
    have hfc := hco.mul_dvd_of_dvd_of_dvd (Nat.modEq_zero_iff_dvd.mp hh) (dvd_add hx hy)
    exact ((Nat.le_of_dvd (by positivity) hfc).not_gt hl).elim

theorem small (ha : ∀ r : ℕ, A ≠ 10^r) (hd : f ∣ A*10^D+1)
    (hl : 10^x+10^y*A^j < f)
    (he : 10^(x+D*j) ≡ 10^y [MOD f]) : j = 0 ∧ x = y :=
  small_common ha hd (Nat.coprime_one_right _) (one_dvd _) (one_dvd _)
    (by simpa only [mul_one] using hl) he

theorem raise (hh : 10^h ≡ 1 [MOD f]) (he : x ≡ y [MOD h]) :
    10^x ≡ 10^y [MOD f] := by
  have red (u : ℕ) : 10^u ≡ 10^(u%h) [MOD f] := by
    have hr := (hh.pow (u/h)).mul_left (10^(u%h))
    rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at hr
    exact hr
  exact (red _).trans (by rw [show x%h=y%h from he];exact (red _).symm)

end DecimalFixedPoint.PowerOrder
