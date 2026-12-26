import PowerRead

/-! # Excluding odd powers of the two codes with up to two zeros appended -/

namespace DecimalFixedPoint.PowerRead

def test (A S : ℕ) : Bool :=
  (List.range 128).all fun i =>
    (List.range 3).all fun z =>
      let c := A^(2*i+1)*10^z
      !Nat.ble c (10^256) || !bad S c

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem test37 : test 37 2187 = true := by decide +kernel

theorem test74 : test 74 2401 = true := by decide +kernel

theorem alone {A S j z C : ℕ} (ht : test A S = true)
    (hj : Odd j) (hj' : j ≤ 256) (hz : z<3) (hc : C≤10^256)
    (he : C=A^j*10^z) : bad S C=false := by
  obtain ⟨i,rfl⟩ := hj
  have h₁ := List.all_eq_true.mp ht i (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ z (List.mem_range.mpr hz)
  simp only [←he,Nat.ble_eq.mpr hc,Bool.not_true,Bool.false_or,Bool.not_eq_true'] at h₂
  exact h₂

end DecimalFixedPoint.PowerRead
