import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Replacing division at infinity by an ordinary polynomial -/

namespace DecimalFixedPoint.Gap

noncomputable section
open Polynomial

variable {j N m : ℕ}

private theorem integer_power (U : ℤ[X]) (hj : 0 < j) (hjN : j ≤ N) (i : ℕ) :
    (m : ℤ) ∣ (hasseDeriv j (U^(m*N.factorial))).coeff i := by
  obtain ⟨b,hb⟩ := Nat.factorial_dvd_factorial hjN
  have hm : (m : ℤ) * N.factorial = (j.factorial : ℤ) * (m*b : ℤ) := by
    rw [hb,Nat.cast_mul]
    ring
  cases j with
  | zero => omega
  | succ j =>
    let V := U^(m*N.factorial-1) * derivative U
    have hd := congrFun (@factorial_smul_hasseDeriv ℤ _ (j+1)) (U^(m*N.factorial))
    rw [Function.iterate_succ_apply,derivative_pow,mul_assoc,iterate_derivative_C_mul] at hd
    have he := congrArg (fun x : ℤ[X] => x.coeff i) hd
    change ((j+1).factorial • (hasseDeriv (j+1) (U^(m*N.factorial)))).coeff i =
      (C ((m*N.factorial : ℕ) : ℤ) * (derivative^[j]) V).coeff i at he
    rw [coeff_smul,nsmul_eq_mul,coeff_C_mul,Nat.cast_mul,hm,mul_assoc] at he
    have hn : ((j+1).factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    exact (mul_left_cancel₀ hn he) ▸ (dvd_mul_of_dvd_left (dvd_mul_right ..) _)

theorem vanish_power (U : (ZMod m)[X]) (hj : 0 < j) (hjN : j ≤ N) :
    hasseDeriv j (U^(m*N.factorial)) = 0 := by
  let φ := Int.castRingHom (ZMod m)
  obtain ⟨P,rfl⟩ := Polynomial.map_surjective φ ZMod.intCast_surjective U
  ext i
  have he := integer_power (m := m) P hj hjN i
  rw [← Polynomial.map_pow,hasseDeriv_coeff,coeff_map,coeff_zero]
  have hz : φ ((hasseDeriv j (P^(m*N.factorial))).coeff i) = 0 := by
    obtain ⟨z,hz⟩ := he
    rw [hz,map_mul]
    simp [φ]
  rw [hasseDeriv_coeff,map_mul,map_natCast] at hz
  exact hz

variable {R : Type*} [CommRing R]

theorem move (U f V : R[X]) (h : ∀ i ≤ j, U * hasseDeriv i f = f * hasseDeriv i U) :
    U * hasseDeriv j (f * V) = f * hasseDeriv j (U * V) := by
  rw [hasseDeriv_mul,hasseDeriv_mul,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  rw [← mul_assoc,← mul_assoc,h ij.1 (by omega)]

theorem clear (U f : (ZMod m)[X]) (hm : 0 < m) (hu : ∃ i, IsUnit (U.coeff i))
    (hj : 0 < j) (hjN : j ≤ N)
    (h : ∀ i ≤ j, U * hasseDeriv i f = f * hasseDeriv i U) :
    hasseDeriv j (f * U^(m*N.factorial-1)) = 0 := by
  have hm' := Nat.mul_pos hm (Nat.factorial_pos N)
  apply Polynomial.eq_zero_of_mul_eq_zero_of_smul U
  · intro r hr
    obtain ⟨i,hi⟩ := hu
    exact hi.mul_right_cancel (by rw [← smul_eq_mul, ← coeff_smul,hr,coeff_zero,zero_mul])
  rw [move _ _ _ h,← pow_succ',Nat.sub_add_cancel hm',vanish_power _ hj hjN,mul_zero]

end
end DecimalFixedPoint.Gap

