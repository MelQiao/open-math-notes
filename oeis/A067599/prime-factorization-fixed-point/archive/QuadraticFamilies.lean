import QuadraticData

/-! # Two residue classes in each of the basic progressions -/

namespace DecimalFixedPoint.DecimalLift

variable {B c r q : ℤ} {u v f : ℕ}

private theorem residue_step (j : ℕ) (h : r ≡ c*10^u [ZMOD B])
    (ht : (1:ℤ) ≡ 10^v [ZMOD B]) : r ≡ c*10^(u+v*j) [ZMOD B] := by
  rw [pow_add,pow_mul,← mul_assoc]
  simpa only [one_pow,mul_one] using h.mul (ht.pow j)

set_option exponentiation.threshold 2000

theorem bound37even {z : Zsqrtd (-370)}
    (j : ℕ) (hp : Prime q) (hf : f ≠ 0) (hn : z.norm=q^f) (hy : ¬q ∣ z.im)
    (hc : IsCoprime q 2177)
    (ht : 1-(-370)*(1*10^(333+930*j))^2=2177*q) :
    part (z-1).norm ∣ 4096000*f^2 := by
  apply seed37even.bound hp hf ht hn hy hc
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  · exact residue_step j (by decide +kernel) (by decide +kernel)

theorem bound37odd {z : Zsqrtd (-370)}
    (j : ℕ) (hp : Prime q) (hf : f ≠ 0) (hn : z.norm=q^f) (hy : ¬q ∣ z.im)
    (hc : IsCoprime q 2177)
    (ht : 1-(-370)*(1*10^(798+930*j))^2=2177*q) :
    part (z-1).norm ∣ 320000*f^2 := by
  apply seed37odd.bound hp hf ht hn hy hc
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  · exact residue_step j (by decide +kernel) (by decide +kernel)

theorem bound74even {z : Zsqrtd (-185)}
    (j : ℕ) (hp : Prime q) (hf : f ≠ 0) (hn : z.norm=q^f) (hy : ¬q ∣ z.im)
    (hc : IsCoprime q 2391)
    (ht : 1-(-185)*(2*10^(68+199*j))^2=2391*q) :
    part (z-1).norm ∣ 32000*f^2 := by
  apply seed74even.bound hp hf ht hn hy hc
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  · exact residue_step j (by decide +kernel) (by decide +kernel)

theorem bound74odd {z : Zsqrtd (-74)}
    (j : ℕ) (hp : Prime q) (hf : f ≠ 0) (hn : z.norm=q^f) (hy : ¬q ∣ z.im)
    (hc : IsCoprime q 2391)
    (ht : 1-(-74)*(1*10^(168+199*j))^2=2391*q) :
    part (z-1).norm ∣ 80000*f^2 := by
  apply seed74odd.bound hp hf ht hn hy hc
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  · exact residue_step j (by decide +kernel) (by decide +kernel)

#print axioms bound37even
#print axioms bound37odd
#print axioms bound74even
#print axioms bound74odd

end DecimalFixedPoint.DecimalLift
