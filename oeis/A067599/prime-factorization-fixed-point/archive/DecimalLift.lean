import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Lifting exponents at 2 and 5, also for quadratic integers -/

namespace DecimalFixedPoint.DecimalLift

variable {R : Type*} [CommRing R] {z : R} {p : ℕ}

private theorem first_order (hz : 20 ∣ z-1) (m : ℕ) :
    ∃ w : R, z^m-1=(z-1)*(m+20*w) := by
  obtain ⟨v,hv⟩ := hz
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨z*a+m*v,?_⟩
    rw [pow_succ,Nat.cast_succ]
    linear_combination z*ha + (z-1)*m*hv

private theorem one_step (hz : 20 ∣ z-1) (hp : p=2 ∨ p=5) :
    ∃ w : R, z^p-1=(z-1)*p*(1+p*w) := by
  obtain ⟨v,hv⟩ := hz
  have he : z=1+20*v := by linear_combination hv
  rcases hp with rfl | rfl
  · exact ⟨5*v,by rw [he];push_cast;ring⟩
  · exact ⟨8*v+160*v^2+1600*v^3+6400*v^4,by rw [he];push_cast;ring⟩

theorem decimal_lift (hz : 20 ∣ z-1) (hp : p=2 ∨ p=5) (e m : ℕ) :
    ∃ w : R, z^(p^e*m)-1=(z-1)*p^e*((m:R)+p*w) := by
  induction e generalizing z with
  | zero =>
    obtain ⟨v,hv⟩ := first_order hz m
    rcases hp with rfl | rfl
    · exact ⟨10*v,by simp only [pow_zero,one_mul,mul_one,hv];push_cast;ring⟩
    · exact ⟨4*v,by simp only [pow_zero,one_mul,mul_one,hv];push_cast;ring⟩
  | succ e ih =>
    obtain ⟨a,ha⟩ := one_step hz hp
    have hz' : 20 ∣ z^p-1 := by
      rw [ha]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hz _) _
    obtain ⟨b,hb⟩ := ih hz'
    refine ⟨a*m+b+p*a*b,?_⟩
    rw [pow_succ' p e,mul_assoc p (p^e),pow_mul,hb,ha]
    ring

#print axioms decimal_lift

end DecimalFixedPoint.DecimalLift
