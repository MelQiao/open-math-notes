import TailHalf
import TailProduct

/-! # Arithmetic for the gap and support estimates of the linear bound -/

namespace DecimalFixedPoint.Gap

private theorem short_peak {M U : ℕ} (hM : 1577 ≤ M)
    (hu : 3 ≤ U) (hu' : U ≤ 5)
    (h : 2^U*M ≤ 2^U*(2*U+6+4+(U+3))+
        (U+4)*(2^U*(3*U+10)+(M+2*U+7))) : False := by
  have hv : U = 3 ∨ U = 4 ∨ U = 5 := by omega
  rcases hv with rfl|rfl|rfl <;> norm_num at h <;> omega

/-- Combining the numerical estimates only. The alternatives are the
inequalities obtained by the slope analysis, not hypotheses on the primes. -/
theorem interval_totals {d D : ℕ}
    (h : 1600 ≤ d → 9*D+25 < d →
      d ≤ 5*D+70 ∨
      ∃ M, d ≤ 6*M + 6 ∧
       (2*M ≤ 2*(22+13)+M+9 ∨
        32*M ≤ 32*22+7*(32*24+M+16) ∨
        (∃ U, 3 ≤ U ∧ U ≤ 5 ∧ d ≤ M+2*U+6+2*3+1 ∧
         2^U*M ≤ 2^U*(2*U+6+4+(U+3))+
           (U+4)*(2^U*(3*U+10)+(M+2*U+7))) ∨
        M+1 ≤ 2*22)) :
    d ≤ max 1599 (9*D+25) := by
  by_contra! hd
  rcases h (by omega) (by omega) with hs|⟨M,hM,hc⟩
  · omega
  rcases hc with h1|h2|⟨U,hu,hu',hm,h3⟩|h4
  · omega
  · omega
  · exact short_peak (by omega) hu hu' h3
  · omega

#print axioms interval_totals

end DecimalFixedPoint.Gap
