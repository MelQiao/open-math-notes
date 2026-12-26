import SplitParity

/-! # The radical of the four terms from a split quadratic -/

namespace DecimalFixedPoint.Affine

variable {M A x y z d t : ℕ}

/-- Any common divisor can be removed twice from the radical budget.
The radical on the left even includes primes lost when normalizing the tuple. -/
theorem split_radical (hm : 0 < M) (hc : M.Coprime 10) (ha : 0 < A)
    (hz : 0 < z) (hp : x*y=z*M^2*A)
    (hx : d ∣ x) (hy : d ∣ y) (hd : d ∣ 100*10^t) :
    d^2 * (∏ p ∈ (x*y*(M*10^t)*(100*10^t)).primeFactors, p) ≤ 10*z*M*A := by
  have ht : d ∣ 10^(2+t) := by simpa only [pow_add, show 10^2 = 100 by rfl] using hd
  have hco : (d^2).Coprime (M^2) :=
    (((hc.symm.pow_left _).of_dvd_left ht).pow_left _).pow_right _
  have hxy : d^2 ∣ M^2*(z*A) := by
    rw [show M^2*(z*A)=x*y by rw [hp]; ring, sq]
    exact Nat.mul_dvd_mul hx hy
  obtain ⟨C,hC⟩ := hco.dvd_of_dvd_mul_left hxy
  have hC0 : 0 < C := Nat.pos_of_ne_zero (by
    intro he
    rw [he, mul_zero] at hC
    exact (Nat.mul_pos hz ha).ne' hC)
  have sub : (x*y*(M*10^t)*(100*10^t)).primeFactors ⊆ (10*M*C).primeFactors := by
    intro p ph
    obtain ⟨hpp,hdv,_⟩ := Nat.mem_primeFactors.mp ph
    refine Nat.mem_primeFactors.mpr ⟨hpp,?_,by positivity⟩
    have ten (h : p ∣ 10) : p ∣ 10*M*C := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    have mid (h : p ∣ M) : p ∣ 10*M*C := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    rw [hp, show z*M^2*A = M^2*(d^2*C) by rw [← hC]; ring,
      show 100*10^t=10^(2+t) by rw [pow_add]; rfl] at hdv
    rcases hpp.dvd_mul.mp hdv with h|h
    · rcases hpp.dvd_mul.mp h with h|h
      · rcases hpp.dvd_mul.mp h with h|h
        · exact mid (hpp.dvd_of_dvd_pow h)
        rcases hpp.dvd_mul.mp h with h|h
        · exact ten (hpp.dvd_of_dvd_pow ((hpp.dvd_of_dvd_pow h).trans ht))
        exact dvd_mul_of_dvd_right h _
      rcases hpp.dvd_mul.mp h with h|h
      · exact mid h
      exact ten (hpp.dvd_of_dvd_pow h)
    exact ten (hpp.dvd_of_dvd_pow h)
  have hr := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub).trans
    (Nat.prod_primeFactors_dvd _)
  apply le_trans (Nat.mul_le_mul_left (d^2) (Nat.le_of_dvd (by positivity) hr))
  rw [show d^2*(10*M*C)=10*M*(d^2*C) by ring, ← hC]
  exact le_of_eq (by ring)

end DecimalFixedPoint.Affine
