import PhaseCert

/-! # Two arithmetic certificates for the rational indices -5/7 and -1 -/

namespace DecimalFixedPoint.Span

variable {k : ℕ}

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

theorem coprime37 (hk : k.Coprime 233233) :
    safe ((37^7*10^19+1)/2177) 930 k := by
  have h₁ : safe 157 930 k :=
    safe.check (v:=12) (j:=2) (hk.of_dvd_right (by decide : 13 ∣ 233233)) (by decide +kernel)
  have h₂ : safe 467 930 k :=
    safe.check (v:=2) (j:=3) (hk.of_dvd_right (by decide : 233 ∣ 233233)) (by decide +kernel)
  have h₃ : safe 5947536369518284077527 930 k :=
    safe.check (v:=540685124501662188866) (j:=5)
      (hk.of_dvd_right (by decide : 11 ∣ 233233)) (by decide +kernel)
  exact (h₁.mul h₂).mul h₃

theorem coprime74 (hk : k.Coprime 2) :
    safe ((74+10^62)/(2391*2)) 199 k := by
  have h₁ : safe 139 199 k :=
    safe.check (v:=69) (j:=2) hk (by decide +kernel)
  have h₂ : safe 150444261905406665884356504758552004068012841922196245513 199 k :=
    safe.check (v:=75222130952703332942178252379276002034006420961098122756) (j:=6)
      hk (by decide +kernel)
  exact h₁.mul h₂

end DecimalFixedPoint.Span
