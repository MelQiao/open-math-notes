import SuffixForms

/-! # The rational point common to every solution with a specified suffix -/

namespace DecimalFixedPoint.Fiber

variable {ι : Type*} {I : Finset ι} {w : ι → ℤ} {i j k : ι → ℕ} {D : ℕ}

/-- x is the product before a specified suffix. The prime immediately
before that suffix divides x, and occurs in the same position in each
encoding. Take a basis (a,c), (b,d) for the congruence lattice. -/
theorem fiber_center {x p L V u C a b c d : ℤ} (hdet : a*d-b*c=V)
    (ha : V ∣ u*a-c) (hb : V ∣ u*b-d) (hu : L*V ∣ u*x-L*p-C)
    (hc : IsCoprime (L*V) C) (hd : ∀ l ∈ I, i l + j l + k l = D)
    (hF : form I w i j k (L*b*p-d*x) (c*x-L*a*p) (L*V) = 0) :
    L*V ∣ form I w i j k (-d) c 0 ∧
    ∀ r s : ℤ, let P := p + c*r + d*s
               IsCoprime P (L*V) → P ∣ x + L*(a*r+b*s) → P ∣ form I w i j k r s 1 := by
  constructor
  · apply to_direction I w i j k hd (U := u) hc _ _ hF
    · rw [Int.modEq_iff_dvd]
      rw [show C * -d - u*(L*b*p-d*x) = d*(u*x-L*p-C)-p*(L*(u*b-d)) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hu d)
        (dvd_mul_of_dvd_right (mul_dvd_mul_left L hb) p)
    · rw [Int.modEq_iff_dvd]
      rw [show C*c-u*(c*x-L*a*p) = p*(L*(u*a-c))-c*(u*x-L*p-C) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right (mul_dvd_mul_left L ha) p)
        (dvd_mul_of_dvd_right hu c)
  · intro r s P hp h
    apply from_center I w i j k hd hp _ _ hF
    · rw [Int.modEq_iff_dvd]
      rw [show L*V*r - (L*b*p-d*x) = d*(x+L*(a*r+b*s))-(L*b)*P by
        unfold P
        rw [← hdet]
        ring]
      exact dvd_sub (dvd_mul_of_dvd_right h d) (dvd_mul_left _ _)
    · rw [Int.modEq_iff_dvd]
      rw [show L*V*s - (c*x-L*a*p) = (L*a)*P-c*(x+L*(a*r+b*s)) by
        unfold P
        rw [← hdet]
        ring]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right h c)

#print axioms fiber_center

end DecimalFixedPoint.Fiber
