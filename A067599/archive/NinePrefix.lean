import CompositeCRT

/-! # Removing the variable prime from the coefficient at the prefix 3^9*l -/

namespace DecimalFixedPoint.Progression

open OeisA67599

theorem nine_prefix {l N : ℕ} (hp : l.Prime) (hN : 2 ≤ N)
    (hl : 3*10^N < 10*l) (hu : 10*l ≤ 6*10^N) :
    let m := 19683*l
    let H := 390*19683*10^N+19683+100
    a m = 390*10^N+10*l+1 ∧
    10*a m+10 < m ∧ m ≤ 100*a m+10 ∧
    ∀ d : ℕ, fits m d ↔ m-10 ∣ H*10^(d+1)+19683 := by
  have hx := Nat.pow_le_pow_right (by decide : 0 < 10) hN
  have hw : (Nat.digits 10 l).length = N := by
    have hi := (Nat.digits_length_le_iff (b := 10) (k := N) (by decide) l).mpr
      (by omega)
    have hlo : 10^(N-1) ≤ l := by
      have := show 10^(N-1)*10 = 10^N by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    have := (Nat.lt_digits_length_iff (b := 10) (k := N-1) (by decide) l).mpr hlo
    omega
  have hmax : ∀ p ∈ Nat.primeFactors 19683, p < l := by
    intro p h
    change p ∈ Nat.primeFactors (3^9) at h
    rw [Nat.primeFactors_prime_pow (by decide) (by decide),Finset.mem_singleton] at h
    omega
  have he : a (3^9) = 39 := by
    rw [a,if_neg (by decide)]
    simp only [(show Nat.Prime 3 by decide).primeFactorsList_pow]
    decide
  intro m H
  have hm : a m = 390*10^N+10*l+1 := by
    change a 19683 = 39 at he
    rw [show m = 19683*l from rfl, append_prime (by decide) hp hmax, he, shift, hw]
    ring
  have hm' : m = 19683*l := rfl
  have hc : (m-10).Coprime 19683 := by
    let g := Nat.gcd (m-10) 19683
    have hg : g ∣ 19683 := Nat.gcd_dvd_right _ _
    have hm₁ : g ∣ m := dvd_mul_of_dvd_left hg l
    have hg' : g ∣ 10 := by
      have h := Nat.dvd_sub hm₁ (Nat.gcd_dvd_left (m-10) 19683)
      rwa [show m-(m-10) = 10 by omega] at h
    have h : g ∣ 1 := Nat.dvd_gcd hg' hg
    exact Nat.eq_one_of_dvd_one h
  have hlin : 19683*a m = H+10*(m-10) := by unfold H; omega
  refine ⟨hm,by omega,by omega,fun d => ?_⟩
  rw [fits, ← hc.dvd_mul_left, show 19683*(10*a m*10^d+1) =
      (m-10)*(10*10^(d+1))+(H*10^(d+1)+19683) by
        rw [show 19683*(10*a m*10^d+1) = (19683*a m)*10^(d+1)+19683 by ring,
          hlin]; ring]
  exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).symm

end DecimalFixedPoint.Progression
