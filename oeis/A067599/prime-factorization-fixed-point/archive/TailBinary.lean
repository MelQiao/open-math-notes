import GapChoose
import Mathlib.Data.ZMod.Basic

/-! # A first odd binomial coefficient cannot serve both ends of a cluster -/

namespace DecimalFixedPoint.Gap

variable {D t r j : ℕ}

private theorem divide_index (hd : 0 < D) (hr : 2^r ∣ D) (hj : 0 < j)
    (ho : ¬2 ∣ D.choose j) : 2^r ∣ j := by
  have he := Nat.add_one_mul_choose_eq (D-1) (j-1)
  rw [Nat.sub_add_cancel hd,Nat.sub_add_cancel hj] at he
  apply ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left r).dvd_of_dvd_mul_left
  rw [← he]
  exact dvd_mul_of_dvd_left hr _

/-- A shifted binomial test. The hypotheses record only the coefficients
available from reduction modulo two and from the low terms modulo four. -/
theorem low_cluster (hd : 0 < D)
    (h : ∀ j, 0 < j → j < t → 2 ∣ D.choose j)
    (hfirst : ∃ z, t ≤ z ∧ z ≤ t+1 ∧ ¬2 ∣ D.choose z)
    (hnext : ∀ j, 2 ≤ j → j+1 < t → 2 ∣ D.choose (j+t) → 4 ∣ D.choose j) :
    t ≤ 3 := by
  by_contra! ht
  obtain ⟨z,hz,hz',ho⟩ := hfirst
  let e := Nat.log 2 (t-1)
  let K := 2^e
  have hk : K ≤ t-1 := Nat.pow_log_le_self _ (by omega)
  have hl : t-1 < 2*K := by
    simpa only [Nat.succ_eq_add_one,pow_succ',K,e] using
      Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (t-1)
  have h2 : 2^(1+e) ∣ D := force_power (k := 1) (by decide) hd
    (fun j hj he => by simpa using h j hj (by change j ≤ K at he; omega))
  have h4 : 4 ∣ D := force_power (e := 1) (k := 1) (p := 2)
    (by decide) hd (fun j hj he => by simpa using h j hj (by norm_num at he; omega))
  have hv := divide_index hd h2 (by omega : 0 < z) ho
  rw [pow_add,pow_one] at hv
  have hze : z = 2*K := by
    obtain ⟨u,hu⟩ := hv
    change z = 2*K*u at hu
    rcases u with _ | _ | u
    · simp at hu; omega
    · simpa using hu
    · have := Nat.mul_le_mul_left (2*K) (show 2 ≤ u+1+1 by omega)
      omega
  have hnext' : 2^(2+e) ∣ D := by
    apply force_power (by decide) hd
    intro i hi hi'
    change i ≤ K at hi'
    by_cases hi1 : i = 1
    · rwa [hi1,Nat.choose_one_right]
    apply hnext _ (by omega) (by omega)
    by_contra hh
    have hv' := divide_index hd h2 (by omega : 0 < i+t) hh
    rw [pow_add,pow_one] at hv'
    obtain ⟨u,hu⟩ := hv'
    change i+t = 2*K*u at hu
    rcases u with _ | _ | u
    · simp at hu; omega
    · simp at hu; omega
    · have := Nat.mul_le_mul_left (2*K) (show 2 ≤ u+1+1 by omega)
      omega
  have hv' := divide_index hd hnext' (by omega : 0 < z) ho
  rw [pow_add] at hv'
  have := Nat.le_of_dvd (by omega : 0 < z) hv'
  change 4*K ≤ z at this
  omega

#print axioms low_cluster

end DecimalFixedPoint.Gap
