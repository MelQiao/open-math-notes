import Rough
import Together
import Mass37
import Mass74

/-! # A progression in each two-prime family with all factors exceeding ten trillion -/

namespace DecimalFixedPoint.Span

open Rays

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem mass_pos (K : ℕ) : 0 < mass K := by
  rw [mass]
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by decide) _)

private theorem mass_dvd (K : ℕ) (h : K+K/2 = 1572864) : Nat.factorial 1572864 ∣ mass K := by
  rw [mass,← h]
  exact dvd_mul_right _ _

/-- The property holds on an entire progression, with no upper limit on the index. -/
theorem rough_pair (s : Series) (hs : s = first ∨ s = second) :
    ∃ r w, 0 < w ∧ ∀ i, Clean s (r+w*i) (mass (2^20)) ∧
      ∀ f, f ∣ s.term (r+w*i) → 1 < f → 10^13 < f := by
  rcases hs with rfl | rfl
  · exact rough (t := 0) (mass_pos (2^20)) first_integral (by decide) (by decide) (mass_dvd _ (by decide)) mass37
  · exact rough (t := 3) (mass_pos (2^20)) second_integral (by decide) (by decide) (mass_dvd _ (by decide)) mass74

theorem rough_late (s : Series) (hs : s = first ∨ s = second) (N : ℕ) :
    ∃ j, N ≤ j ∧ ∀ f, f ∣ s.term j → 1 < f → 10^13 < f := by
  obtain ⟨r,w,hw,h⟩ := rough_pair s hs
  exact ⟨r+w*N,(Nat.le_mul_of_pos_left N hw).trans (Nat.le_add_left _ _),(h N).2⟩

/-- An arbitrary extra list can be excluded while retaining both the factor
bound and coprimality across all gaps up to 1,572,864. -/
theorem joint_pair (s : Series) (hs : s = first ∨ s = second)
    (F : Finset ℕ) (hf : F.card ≤ 84864) :
    ∃ r w, r < w ∧ ∀ i, Free s F (r+w*i) := by
  rcases hs with rfl | rfl
  · exact simultaneous (t := 0) first_integral (by decide) (by decide) (by decide) hf
      (mass_dvd (2^20) (by decide)) (mass_pos _) mass37
  · exact simultaneous (t := 3) second_integral (by decide) (by decide) (by decide) hf
      (mass_dvd (2^20) (by decide)) (mass_pos _) mass74

end DecimalFixedPoint.Span
