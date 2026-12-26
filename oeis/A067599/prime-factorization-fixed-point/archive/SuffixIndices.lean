import SuffixPartial

/-! # The two projections and the common divisor of the translated indices -/

namespace DecimalFixedPoint.Fiber

/-- The equality is the scaling rule for the l-th coefficient after
subtracting the mean root. The coefficient includes its common denominator. -/
theorem two_projections {A B c V : ℕ} (l : ℕ) (hu : c.Coprime V)
    (he : A*(c+2*V)^l=B*(c+V)^l) (ha : A < (c+V)^l) : A=0 := by
  have hc : (c+V).Coprime (c+2*V) := by
    rw [show c+2*V=c+V+V by omega]
    simpa using hu
  have hd : (c+V)^l ∣ A*(c+2*V)^l := he.symm ▸ dvd_mul_left _ _
  have h := ((hc.pow_left l).pow_right l).dvd_of_dvd_mul_right hd
  by_contra hn
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h).not_gt ha

private theorem gcd_capture {u w b : ℕ} (k : ℕ) (h : u ∣ b*w^k) :
    u ∣ b*(u.gcd w)^k := by
  induction k generalizing b with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,← mul_assoc] at h
    have hd : u ∣ u.gcd w*(b*w^k) := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_right _ _) (by rwa [mul_comm])
    rw [← mul_assoc] at hd
    rw [pow_succ,← mul_assoc,mul_comm _ (u.gcd w),← mul_assoc]
    exact ih hd

/-- A nonzero translated coordinate is a signed divisor of the same
integer for every point. The factor p must be larger than the common gcd. -/
theorem index_divisor {U W D B μ V : ℤ} {p k : ℕ}
    (hp : p.Prime) (he : μ*U+V*W=D*p)
    (hf : U.natAbs.gcd W.natAbs < p) (hd : U ∣ B*W^k) :
    U ∣ B*D^k := by
  let f := U.natAbs.gcd W.natAbs
  have h₁ : f ∣ D.natAbs*p := by
    have hh : (↑f : ℤ) ∣ D*p := by
      rw [← he]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left U W) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right U W) _)
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hh
  have h₂ : f ∣ D.natAbs := by
    by_cases hz : f = 0
    · rw [hz,zero_dvd_iff,mul_eq_zero] at h₁
      rw [hz,zero_dvd_iff]
      exact h₁.resolve_right hp.ne_zero
    have hc := hp.coprime_iff_not_dvd.mpr
      (fun h => hf.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h))
    exact hc.symm.dvd_of_dvd_mul_right h₁
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow] at hd ⊢
  exact (gcd_capture k hd).trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd h₂ k))

#print axioms two_projections
#print axioms index_divisor

end DecimalFixedPoint.Fiber
