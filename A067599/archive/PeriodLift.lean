import Progression

/-! # Short periods of the divisor required by the last block -/

namespace DecimalFixedPoint.Progression

open OeisA67599

variable {d h m M p f : ℕ}

theorem order_iff {h : ℕ} : period m ∣ h ↔ m-10 ∣ 10^h - 1 := by
  have hh : 1 ≤ 10^h := Nat.one_le_pow _ _ (by decide)
  rw [period, orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' hh,
    ← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

private theorem rotate (hf : f ∣ 10^h-1) (d : ℕ) :
    10^(d+1) ≡ 10^(d%h+1) [MOD f] := by
  have hh : 1 ≤ 10^h := Nat.one_le_pow _ _ (by decide)
  have hq := ((Nat.modEq_iff_dvd' hh).mpr hf).symm.pow (d/h)
  rw [one_pow, ← pow_mul] at hq
  have hh' := hq.mul_right (10^(d%h+1))
  rw [one_mul,← pow_add,← add_assoc,add_comm (h*(d/h)),Nat.mod_add_div] at hh'
  exact hh'

theorem short (hd : fits m d) (hf : f ∣ m-10) (hp : f ∣ 10^h-1) :
    f ∣ a m * 10^(d%h+1) + 1 := by
  have ht : f ∣ a m * 10^(d+1) + 1 := by
    rw [show a m*10^(d+1)=10*a m*10^d by ring]
    exact dvd_trans hf hd
  exact Nat.modEq_zero_iff_dvd.mp
    ((((rotate hp d).mul_left (a m)).add_right 1).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr ht))

def sparse (M p j : ℕ) :=
  M + (10*M*a M*shift p+(M+100))*10^j

/-- After one more prime of multiplicity one has been specified, the only
dependence on p on the right is through the number of digits of p. -/
theorem short_gcd (hm : 2 ≤ M) (hp : p.Prime) (hmax : ∀ x ∈ M.primeFactors, x < p)
    (hd : fits (M*p) d) (hh : 0 < h) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ h ∧
      Nat.gcd (M*p-10) (10^h-1) ∣ sparse M p j := by
  let f := Nat.gcd (M*p-10) (10^h-1)
  let j := d%h+1
  have hf : f ∣ M*p-10 := Nat.gcd_dvd_left _ _
  have hx : f ∣ 10^h-1 := Nat.gcd_dvd_right _ _
  have hv := short hd hf hx
  have hl : 10 ≤ M*p := by
    by_contra! h
    have hz : M*p-10=0 := by omega
    unfold fits at hd
    rw [hz,zero_dvd_iff] at hd
    omega
  refine ⟨j,by unfold j; omega,by unfold j; have := Nat.mod_lt d hh; omega,?_⟩
  have he : sparse M p j + (M*p-10)*(10*10^j) =
      M*(a (M*p)*10^j+1) := by
    rw [append_prime hm hp hmax]
    unfold sparse
    zify [hl]
    ring
  refine (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hf (10*10^j))).mpr ?_
  rw [he]
  exact dvd_mul_of_dvd_right hv _

end DecimalFixedPoint.Progression
